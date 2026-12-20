module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Embers
public import OAI.NumberTheory.RankCircuits.XL.Classic.Twist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open Classic Topology
namespace Extension

def clip (B : ℕ) : MultWt where
  hom :=
    { toFun := fun n => if Rough B n then 1 else 0
      map_one' := ite_eq_left (rough_one _)
      map_mul' := by intro n m; by_cases h : Rough B n <;> simp [rough_mul,h] }
  bound n := by change ‖if Rough B n then (1:ℂ) else 0‖ ≤ 1; split <;> simp

lemma clip_eq (B n : ℕ) : clip B n = if Rough B n then 1 else 0 := rfl

lemma finite (B : ℕ) (E : Echo) (h : E ∈ Echo.organic) :
    E - Echo.twist (clip B) E ∈ Echo.finitePart := by
  have fin : {p : Primes | ¬ B < p.val}.Finite :=
    large_val B
  rw [show E - Echo.twist (clip B) E = ∑ p ∈ fin.toFinset, Echo.part p E by
    ext q
    rw [Echo.sum_apply,Echo.sub_apply,Echo.twist_apply]
    simp only [Echo.part_apply,Finset.sum_ite_eq,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    rw [ppn,map_pow,clip_eq]
    by_cases hb : B < q.p.val <;> simp [rough_prime q.p,hb,q.k_pos.ne']]
  exact sum_mem fun p _ => h p

lemma clipped {J : ℕ} {a} {E : Echo}
    (ha : a ∈ embers)
    (agree : ∀ n, 0 < n → Rough J n → E.coeff n = a n) :
    (Echo.twist (clip (max J trio)) E).coeff ∈ embers := by
  classical
  let B := max J trio.val
  let : NeZero B.factorial := ⟨Nat.factorial_ne_zero _⟩
  convert Embers.color ha (fun j : ZMod B.factorial => if IsUnit j then 1 else 0) using 1
  funext n
  rw [Echo.twist_coeff,clip_eq]
  change (if Rough B n then _ else _) * _ = _
  simp only [ZMod.isUnit_iff_coprime,← rough_factorial]
  split
  next h =>
    have pos : 0 < n := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (h trio (dvd_zero _)).not_ge (le_max_right ..))
    rw [agree n pos (h.mono (le_max_left ..))]
  simp

def Ratio (s : ℂ) (E : Echo) :=
  ∃ x y : ℂ → ℂ, Differentiable ℂ x ∧ Differentiable ℂ y ∧ x s ≠ 0 ∧ y s ≠ 0 ∧
    ∀ z : ℂ, 1 < z.re → E.L z * y z = x z

lemma ratio {s : ℂ} (hs : 0 < s.re) (E : Echo) (h : E ∈ Echo.finitePart) : Ratio s E := by
  have one : Differentiable ℂ (fun _ : ℂ => (1:ℂ)) := differentiable_const _
  refine Echo.finite_ind (P := Ratio s) h ?_ ?_ ?_ ?_
  · intro a _
    exact ⟨_,_,one,a.diff_pol,one_ne_zero,a.pol_ne hs,fun z h => by
      have pos := lt_trans zero_lt_one h
      rw [a.L_eq pos, inv_mul_cancel₀ (a.pol_ne pos)]⟩
  · exact ⟨_,_,one,one,one_ne_zero,one_ne_zero,by simp⟩
  · intro _ _ _ _ h j
    obtain ⟨_,_,dx,dy,x,y,e⟩ := h
    obtain ⟨_,_,du,dv,u,v,d⟩ := j
    exact ⟨_,_,dx.mul du,dy.mul dv,mul_ne_zero x u,mul_ne_zero y v,fun z h => by
      rw [Pi.mul_apply,Pi.mul_apply,Echo.L_add _ _ h,mul_mul_mul_comm,e z h,d z h]⟩
  · intro E _ h
    obtain ⟨_,_,dx,dy,x,y,e⟩ := h
    exact ⟨_,_,dy,dx,y,x,fun z h => by
      rw [Echo.L_neg _ h,← e z h,inv_mul_cancel_left₀ (E.L_ne z)]⟩

/-- Rough modularity suffices. -/
lemma regular {J : ℕ} {a} {E : Echo}
    (ha : a ∈ embers)
    (agree : ∀ n, 0 < n → Rough J n → E.coeff n = a n)
    (nice : E ∈ Echo.organic)
    {N μ A B} (r : Reflect E 1 N μ A B) {s : ℂ} (pos : 0 < s.re) :
    Regular A B s := by
  let F := Echo.twist (clip (max J trio)) E
  obtain ⟨C,dc,hc⟩ := Embers.continueL F (clipped ha agree)
  obtain ⟨x,y,dx,dy,_,hy,e⟩ := ratio pos (E-F) (finite _ _ nice)
  let g := scale N * C * x
  have dg : Differentiable ℂ g := ((diff_scale _).mul dc).mul dx
  have eq (z : ℂ) : A z * y z = g z * B z := by
    refine entire_right (r.da.mul dy) (dg.mul r.db) (fun z h => ?_) z
    have split : E.L z = F.L z * (E-F).L z := by
      rw [← Echo.L_add _ _ h, add_sub_cancel]
    simp only [g,Pi.mul_apply,r.eq z h,completed,zpow_one,hc z h]
    rw [split,← e z h]
    ring
  refine ⟨g / y,(dg.analyticAt s).div (dy.analyticAt s) hy,?_⟩
  filter_upwards [dy.continuous.continuousAt.eventually_ne hy] with z hz
  rw [Pi.div_apply,div_mul_eq_mul_div, eq_div_iff hz,eq]

end Extension

end OAI.NumberTheory.RankCircuits.LT.Outer
