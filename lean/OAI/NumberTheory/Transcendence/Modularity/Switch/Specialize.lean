module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Interpolation
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Trajectory
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Intersection

/-!
# Good specializations

Every rational trajectory has a real open interval of strict negative
discriminant. Specialize by interpolation, close to 0 at prescribed
finite places, to get a Firm short equation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Polynomial Filter Topology

namespace Trajectory

variable {k : Kind}

/-- Otherwise w would be nonnegative with simple roots, hence positive.
Then s/w is strictly decreasing, impossible. -/
theorem Sol.negative {c d : ℝ} {T : Trajectory ℝ} (h : T.Sol k c d) :
    ∃ x : ℝ, T.disc.eval x < 0 := by
  by_contra! hn
  have e (x : ℝ) : T.disc.eval x = (c^3-d^2) * (T.w.eval x) ^ k.p := by
    rw [disc,h.klein]; simp
  have h0 : 0 < c^3 - d^2 := by
    refine lt_of_le_of_ne ?_ h.nonsing.symm
    simpa [e, h.w₀] using hn 0
  have hw (x : ℝ) : 0 < T.w.eval x := by
    have nn (y : ℝ) : 0 ≤ T.w.eval y :=
      k.odd.pow_nonneg_iff.mp <| nonneg_of_mul_nonneg_right (e y ▸ hn y) h0
    refine (nn x).lt_of_ne (fun z ↦ h.simple z.symm ?_)
    have hm : IsLocalMin (fun y ↦ T.w.eval y) x :=
      Eventually.of_forall (fun y ↦ z.symm.trans_le (nn y))
    exact hm.hasDerivAt_eq_zero (T.w.hasDerivAt x)
  have hc (x : ℝ) : 0 < T.c.eval x := by
    have : 0 < T.disc.eval x := (e x).symm ▸ mul_pos h0 (pow_pos (hw x) _)
    simp [disc] at this
    exact (by decide : Odd 3).pow_pos_iff.mp (by nlinarith)
  have dw (x : ℝ) : (derivative T.w).eval x = (k.m+1 : ℝ)*T.s.eval x := by
    simp [h.dw]
  have anti : StrictAnti (fun x ↦ T.s.eval x / T.w.eval x) := by
    refine strictAnti_of_deriv_neg (fun x ↦ ?_)
    rw [((T.s.hasDerivAt x).fun_div (T.w.hasDerivAt x) (hw x).ne').deriv, dw]
    apply div_neg_of_neg_of_pos _ (pow_pos (hw x) _)
    have E := congrArg (eval x) h.ds
    simp at E
    nlinarith [mul_pos (show (0:ℝ)<k.m by exact_mod_cast k.m_pos) (hc x)]
  obtain ⟨y,hy,h1⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((T.w.abs_tendsto_atTop h.degree_w).eventually (eventually_gt_atTop 1))).exists
  rw [abs_of_pos (hw y)] at h1
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _
    (fun x => (derivative T.w).eval x) hy T.w.continuous.continuousOn
    (fun x _ => T.w.hasDerivAt x)
  have : T.s.eval x / _ < _ / _ := anti hx.1
  rw [h.s₀,zero_div,div_lt_iff₀ (hw x), zero_mul] at this
  rw [dw,h.w₀,sub_zero] at he
  exact lt_asymm (mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<k.m+1) this)
    (he.symm ▸ div_pos (sub_pos.mpr h1) hy)

end Trajectory

namespace Interpolation

variable (p : ℕ) [Fact p.Prime]

theorem factorial_zero :
    Tendsto (fun n : ℕ => (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))) _ hε).exists
  rw [dist_zero_right] at hi
  filter_upwards [eventually_ge_atTop (p^i)] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (pow_pos (Fact.out (p := p.Prime)).pos _) hn
  have : ‖(m : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) m
  rw [dist_zero_right,hm,Nat.cast_mul,Nat.cast_pow,norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) this) hi

theorem den_one :
    Tendsto (fun n => (denominator n : ℚ_[p])) atTop (𝓝 1) := by
  simpa [denominator] using (factorial_zero p).add_const 1

theorem tendsto_padic (a : ℚ) : Tendsto (↑) (samples a) (𝓝 (a : ℚ_[p])) := by
  have h := (factorial_zero p).const_add (a : ℚ_[p])
  rw [add_zero] at h
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  refine eventually_samples.mpr ?_
  filter_upwards [h.eventually (Eventually.eventually_nhds hs)] with i hi
  have ht := ((tendsto_const_nhds (x := (i.factorial : ℚ_[p]))).div
    (den_one p) one_ne_zero).const_add (a : ℚ_[p])
  rw [div_one] at ht
  push_cast
  exact (ht.mono_left (Ultrafilter.of_le _)).eventually hi

def center (a : ℚ) (n : ℕ) : ℚ := a * (1 - 1 / denominator n)

theorem center_real (a : ℚ) :
    Tendsto (fun n => (center a n : ℝ)) (U : Filter ℕ) (𝓝 a) := by
  simpa [center] using (tendsto_const_nhds (x := (a : ℝ))).mul
    ((tendsto_const_nhds (x := 1)).sub ((tendsto_const_nhds (x := 1)).div_atTop den_large))

def around (a : ℚ) : Filter ℚ := (U : Filter ℕ).bind (fun n => samples (center a n))

theorem around_padic (a : ℚ) : Tendsto (↑) (around a) (𝓝 (0 : ℚ_[p])) := by
  have ht : Tendsto (fun n => (center a n : ℚ_[p])) (U : Filter ℕ) (𝓝 0) := by
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
    simpa [center] using (tendsto_const_nhds (x := (a : ℚ_[p]))).mul
      ((tendsto_const_nhds (x := 1)).sub
        ((tendsto_const_nhds (x := 1)).div (den_one p) one_ne_zero))
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  rw [around,eventually_bind]
  filter_upwards [ht.eventually (Eventually.eventually_nhds hs)] with n hn
  exact (tendsto_padic p _).eventually hn

instance (a : ℚ) : (around a).NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _ in around a, False := by simp [h]
  rw [around,eventually_bind] at this
  exact this.exists.choose_spec.exists.choose_spec

end Interpolation

namespace Trajectory

open Interpolation

def A {K : Type*} [Field K] (T : Trajectory K) (x : K) : K := T.c.eval x / 144

def B {K : Type*} [Field K] (T : Trajectory K) (x : K) : K := -T.d.eval x / 1728

variable {k : Kind} {T : Trajectory ℚ} {c d : ℚ}

theorem dis_eq (x : ℚ) : dis (T.A x) (T.B x) = T.disc.eval x / 1728 := by
  simp [A,B,dis,disc]
  ring

theorem Sol.sample (h : T.Sol k c d) {a : ℚ} (ha : T.disc.eval a < 0) :
    ∀ᶠ x in samples a, Firm (T.A x) (T.B x) := by
  let T' := T.map (algebraMap ℚ ℝ)
  let f := algebraMap ℝ (AlgebraicClosure ℝ)
  have h' := (h.map (algebraMap ℚ ℝ)).map f
  have ns (r : ℚ) (hr : r < 0) :
      ∀ᶠ x in samples a, ¬ IsSquare (r * T.disc.eval x) := by
    simp_rw [← eval_C_mul]
    apply Interpolation.nonsquare
    · simpa using mul_pos_of_neg_of_neg hr ha
    intro P e
    have rn : f (algebraMap ℚ ℝ r) ≠ 0 :=
      (_root_.map_ne_zero f).mpr ((_root_.map_ne_zero _).mpr hr.ne)
    apply h'.nonsquare rn (P.map f)
    rw [← Polynomial.map_pow,e,realPoly,Polynomial.map_mul,Polynomial.map_mul,
      map_C,map_C,map_disc,map_disc]
  have cn (P : ℝ[X]) : P^3 - 3*T'.c*P - 2*T'.d ≠ 0 := by
    intro e
    apply h'.no_cubic (P.map f)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_zero, T', map_c, map_d] using congrArg (Polynomial.map f) e
  filter_upwards [cubic T.c T.d (by simpa [disc] using ha) cn,
    ns (-1/1728) (by norm_num), ns (-2/1728) (by norm_num)] with x hx hx₁ hx₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [dis_eq,disc,eval_sub,eval_pow,eval_pow]
    exact div_neg_of_neg_of_pos hx.1 (by norm_num)
  · intro y e
    apply hx.2 (12*y)
    unfold A B at e
    linear_combination 1728*e
  · rwa [dis_eq, show -(T.disc.eval x / 1728) = -1/1728*T.disc.eval x by ring]
  · rwa [dis_eq, show -2*(T.disc.eval x / 1728) = -2/1728*T.disc.eval x by ring]

theorem Sol.good (h : T.Sol k c d) :
    ∃ l : Filter ℚ, l.NeBot ∧
      (∀ (p : ℕ) [Fact p.Prime], Tendsto (↑) l (𝓝 (0 : ℚ_[p]))) ∧
      (∀ᶠ x in l, Firm (T.A x) (T.B x)) := by
  obtain ⟨x,hx⟩ := (h.map (algebraMap ℚ ℝ)).negative
  rw [← map_disc] at hx
  let P := realPoly T.disc
  obtain ⟨a,(ha : P.eval (a : ℝ) < 0)⟩ := Rat.denseRange_cast.mem_nhds
    (P.continuousAt.eventually (gt_mem_nhds hx))
  have ht := (center_real a).eventually (P.continuousAt.eventually (gt_mem_nhds ha))
  refine ⟨around a, inferInstance, fun p _ => around_padic p a, ?_⟩
  rw [around,eventually_bind]
  filter_upwards [ht] with n hn
  apply h.sample
  simpa [P] using hn

end Trajectory
end OAI.NumberTheory.Transcendence.Modularity.Switch
