module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Mirror
public import OAI.NumberTheory.RankCircuits.XL.Seed.Leaf

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-!
Conductors are determined by the good Euler factors,
for echoes with FE and virtual unitary factors at bad primes.
-/

open DirSeries Filter
open scoped Topology ComplexConjugate

namespace Conductor

/-- Asymptotic properties of products of elementary Euler polynomials. -/
structure Poly (A : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ A
  pos : Tendsto (fun x : ℝ ↦ ‖A x‖) atTop (𝓝 1)
  neg : ∃ b : ℝ, Tendsto (fun x : ℝ ↦ ‖A (1-x)‖ * Real.exp ((1-x)*b)) atTop (𝓝 1)

lemma one : Poly (fun _ ↦ 1) :=
  ⟨differentiable_const _, by simp,0,by simp⟩

lemma Poly.mul {A B} (h : Poly A) (g : Poly B) : Poly (fun s ↦ A s * B s) where
  diff := h.diff.mul g.diff
  pos := by simpa [norm_mul] using h.pos.mul g.pos
  neg := by
    obtain ⟨a,l⟩ := h.neg
    obtain ⟨b,m⟩ := g.neg
    refine ⟨a+b, ?_⟩
    have := l.mul m
    rw [one_mul] at this
    exact this.congr (fun x ↦ by rw [norm_mul,mul_add,Real.exp_add]; ring)

lemma leaf (a : Leaf) (ha : ‖a.u‖ = 1) : Poly a.pol := by
  have b := Real.log_pos (show (1:ℝ) < a.n by exact_mod_cast a.n_one)
  refine ⟨a.diff_pol, ?_, Real.log a.n, ?_⟩
  · have hz : Tendsto (fun x : ℝ ↦ wt x a.n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_wt, Complex.ofReal_re]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_mul_const b)
    simpa [Leaf.pol] using (hz.const_mul a.u).const_sub 1 |>.norm
  · have hz : Tendsto (fun x : ℝ ↦ (Real.exp ((1-x)*Real.log a.n) : ℂ)) atTop (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      have : Tendsto (fun x : ℝ ↦ 1-x) atTop atBot := tendsto_atBot.2
        (fun c ↦ (eventually_ge_atTop (1-c)).mono (by intros; linarith))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp (this.atBot_mul_const b))
    have := (hz.sub_const a.u).norm
    rw [zero_sub,norm_neg,ha] at this
    apply this.congr
    intro x
    set t := (1-x)*Real.log a.n
    have e : wt (1-x) a.n = (Real.exp t : ℂ)⁻¹ := by
      rw [wt,neg_mul,Complex.exp_neg,Complex.ofReal_exp]
      unfold t
      rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    conv => rhs; rhs; rw [← Real.norm_of_nonneg (Real.exp_pos t).le,← Complex.norm_real]
    rw [← norm_mul,Leaf.pol,e, sub_mul,one_mul,mul_assoc,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),mul_one]

lemma realize {E : Echo} (h : E ∈ Echo.finitePart) :
    ∃ A B, Poly A ∧ Poly B ∧ ∀ s : ℂ, 1 < s.re → A s = E.L s * B s := by
  refine Echo.finite_ind (P := fun E ↦ ∃ A B, Poly A ∧ Poly B ∧
    ∀ s : ℂ, 1 < s.re → A s = E.L s * B s) h ?_ ?_ ?_ ?_
  · intro a ha
    exact ⟨_,_,one,leaf a ha.norm,fun s h ↦ by
      have k := lt_trans zero_lt_one h
      rw [Leaf.L_eq _ k,inv_mul_cancel₀ (a.pol_ne k)]⟩
  · exact ⟨_,_,one,one,by simp⟩
  · intro E F _ _ i j
    obtain ⟨_,_,a,b,e⟩ := i
    obtain ⟨_,_,c,d,f⟩ := j
    exact ⟨_,_,a.mul c,b.mul d,fun s h ↦ by rw [e s h,f s h,Echo.L_add _ _ h]; ring⟩
  · intro E _ i
    obtain ⟨_,_,a,b,e⟩ := i
    exact ⟨_,_,b,a,fun s h ↦ by rw [e s h,Echo.L_neg _ h,inv_mul_cancel_left₀ (E.L_ne s)]⟩

private lemma affine {a b : ℝ}
    (h : Tendsto (fun x ↦ Real.exp (x*a + (1-x)*b)) atTop (𝓝 1)) : a = 0 := by
  have l : Tendsto (fun x ↦ x*a + (1-x)*b) atTop (𝓝 0) := by
    simpa only [Real.log_exp,Real.log_one] using h.log one_ne_zero
  have t : Tendsto (fun x : ℝ ↦ x+x-1) atTop atTop :=
    tendsto_atTop.2 (fun c ↦ (eventually_ge_atTop ((c+1)/2)).mono (by intros; linarith))
  have := (l.add l).sub (l.comp t)
  rw [add_zero,sub_zero] at this
  exact tendsto_nhds_unique tendsto_const_nhds
    (this.congr (fun x ↦ by rw [Function.comp_apply]; ring))

lemma unit {E : Echo} {N : ℚ} {μ : ℂ}
    (h : Mirror E 0 N μ) (fin : E ∈ Echo.finitePart) : N = 1 := by
  obtain ⟨_,_,r⟩ := h
  obtain ⟨A,B,pa,pb,right⟩ := realize fin
  set l := Real.log N / 2
  have eq (x : ℝ) :
      Real.exp (x*l) * ‖A x‖ * ‖B (1-x)‖ =
      Real.exp ((1-x)*l) * ‖A (1-x)‖ * ‖B x‖ := by
    have fe := r.transfer (C := fun s ↦ scale N s * A s) ((diff_scale N).mul pa.diff)
      pb.diff (fun s h ↦ by rw [right s h,completed,zpow_zero,mul_one,mul_assoc]) x
    have := congrArg (‖·‖) fe
    simpa [flip,norm_mul,r.norm,scale,norm_wave,l] using this
  obtain ⟨a,ha⟩ := pa.neg
  obtain ⟨b,hb⟩ := pb.neg
  suffices l = 0 by
    have n : (N : ℝ) = 1 := by
      rw [← Real.exp_log (Rat.cast_pos.mpr r.pos),
        show Real.log N = 0 by unfold l at this; linarith, Real.exp_zero]
    exact_mod_cast n
  have hn := ha.mul pb.pos
  have hd := pa.pos.mul hb
  rw [one_mul] at hn hd
  have ratio := hn.div hd one_ne_zero
  rw [div_one] at ratio
  apply affine (b := a-b-l)
  refine ratio.congr' ?_
  filter_upwards [hd.eventually_ne one_ne_zero] with x hx
  rw [Pi.div_apply,div_eq_iff hx]
  rw [mul_sub,mul_sub,Real.exp_add,Real.exp_sub,Real.exp_sub]
  field_simp
  linear_combination -eq x

end Conductor

lemma Mirror.unique_conductor {E F : Echo} {d : ℤ} {N M : ℚ} {μ ν : ℂ}
    (h : Mirror E d N μ) (g : Mirror F d M ν)
    (eo : E ∈ Echo.organic) (fo : F ∈ Echo.organic)
    (t : Finset Nat.Primes) (agree : ∀ q : PP, q.p ∉ t → E q = F q) :
    N = M := by
  have r := h.sub g
  rw [sub_self] at r
  exact (div_eq_one_iff_eq g.pos.ne').mp
    (Conductor.unit r ((E-F).finite_of_sparse (sub_mem eo fo) t
      (fun q h ↦ by rw [Echo.sub_apply,agree q h,sub_self])))
