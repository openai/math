module

public import OAI.NumberTheory.Langlands.LMS.ArithMix
public import OAI.NumberTheory.Langlands.EN.IsHN
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.LMS.Cap
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Promoting the arithmetic optimizer

Unrestricted tensor references; monotonicity; comparison from estimates
on J. Neutral rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup

open EN

variable {C : Ac} [Tensor C] [Rows C] {V : Type} (D : ArithSetup C V)
variable {A B : Row C} {S : RefSpec V}

/-- Include submodularity for all lists. -/
structure Sorted : Prop extends D.Theory where
  submod {A : Row C} : D.Neutral A → ∀ {S : RefSpec V}, S.Valid D.wt →
    ∀ (z : D.Refs S A) (x y : D.G A),
      D.cost S z (x ⊔ y) + D.cost S z (x ⊓ y) ≤ D.cost S z x + D.cost S z y

def shiftRefs (z : D.Refs S A) (t : S.ι → ℝ) : D.Refs S A := fun i => shift (z i) (t i)

namespace Sorted

variable {D} (h : D.Sorted) (ha : D.Neutral A) (hs : S.Valid D.wt)

include h ha hs

theorem isHN (z : D.Refs S A) :
    IsHN (D.cost S z) (D.minimizer S z) := by
  have := h.cone
  exact (h.goodHeight ha).isHN_aug hs z

theorem continuity :
    Continuous (D.minimizer S : D.Refs S A → _) := by
  have := h.cone
  exact (h.goodHeight ha).continuous_hn_aug hs continuous_apply

private theorem sort (z : D.Refs S A) (x y : D.G A) :
    D.obj S z (x ⊔ y) + D.obj S z (x ⊓ y) ≤ D.obj S z x + D.obj S z y := by
  have k := BTMetric.dist_sup_add_dist_inf x y 0 0
  rw [sup_idem, inf_idem] at k
  unfold ArithSetup.obj EN.obj
  rw [add_coe_add_coe, add_coe_add_coe]
  apply add_le_add (h.submod ha hs z x y)
  norm_cast
  linarith

variable [JTheory.{0}]

private theorem solves (z : D.Refs S A) :
    Cap.Solves (D.obj S z) (D.minimizer S z) where
  not_top := by
    rw [ArithSetup.obj, (h.isHN ha hs z).obj_value]
    exact EReal.coe_ne_top _
  not_bot := by
    rw [ArithSetup.obj, (h.isHN ha hs z).obj_value]
    exact EReal.coe_ne_bot _
  min := (h.isHN ha hs z).min
  sort := h.sort ha hs z
  slope ε := by
    use ε^2 / 2 + ε * ∑ i, S.w i * rk (z i)
    intro p
    rw [obj_eq, obj_eq, h.height_shift ha, h.toGood.optimizer.charge_shift,
      BTMetric.dist_shift_left_sq, D.G.mass, D.G.rk_zero, add_coe_add]
    congr 2
    ring

omit h ha hs [JTheory] in
private theorem changeObj (z w : D.Refs S A) (x : D.G A) :
    D.obj S w x = D.obj S z x + ↑(D.charge S z x - D.charge S w x) := by
  rw [obj_eq, obj_eq, add_coe_add, sub_add_sub_cancel]

theorem monotone : Monotone (D.minimizer S : D.Refs S A → _) := by
  intro z w hz
  let x := D.minimizer S z
  let y := D.minimizer S w
  suffices gap x (shift y 0) ≤ 0 by
    simpa using this
  apply le_of_tendsto ((continuous_gap_shift x y).continuousWithinAt
    (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have k := Cap.pressure (h.solves ha hs z) (h.solves ha hs w)
    (changeObj z w) he.le 0
  simp only [zero_add, shift_zero, zero_mul, add_zero] at k
  have d := h.toGood.optimizer.charge_diff hs (Cap.sandwich x y he.le).1 hz
  exact nonpos_of_mul_nonpos_right (k.trans (by linarith)) he

omit ha hs in
private theorem shiftRefs_obj (z : D.Refs S A) (t : S.ι → ℝ) (x : D.G A) :
    D.obj S (D.shiftRefs z t) x =
      D.obj S z x + ↑(-((∑ i, S.w i * t i) * rk x) : ℝ) := by
  have := h.cone
  rw [changeObj z]
  congr 2
  unfold charge lossSum shiftRefs
  simp only [D.sunMap_J_eq, Solar.laws _ |>.J_shift_right, mul_add,
    ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem shiftRefs_minimizer (z : D.Refs S A) (t : S.ι → ℝ) :
    D.minimizer S (D.shiftRefs z t) = shift (D.minimizer S z) (∑ i, S.w i * t i) := by
  let s := ∑ i, S.w i * t i
  obtain ⟨c,hc⟩ := (h.solves ha hs z).slope s
  have e (x : D.G A) :
      D.obj S (D.shiftRefs z t) x + ↑c = D.obj S z (shift x (-s)) := by
    rw [h.shiftRefs_obj, hc, add_coe_add, add_comm (-(_ * _)), sub_eq_add_neg]
  symm
  apply h.toGood.optimizer.unique ha hs
  apply (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
  rw [e, e, shift_shift, add_neg_cancel, shift_zero]
  exact h.toGood.optimizer.min ha hs ..

theorem tensor (hb : D.Neutral B) (z : D.Refs S A) (w : D.Refs S B) :
    D.minimizer S (D.mul S z w) = D.G.mul (D.minimizer S z) (D.minimizer S w) := by
  let u := fun i => -rk (z i)
  let v := fun i => -rk (w i)
  have e : D.mul S (D.shiftRefs z u) (D.shiftRefs w v) =
      D.shiftRefs (D.mul S z w) (fun i => u i + v i) := by
    ext i
    exact (D.system _).shift_mul_shift ..
  have k : D.minimizer S (D.mul S (D.shiftRefs z u) (D.shiftRefs w v)) = _ :=
    h.minimizer_mul ha hb hs _ _
      (by simp [shiftRefs, rk_shift, LMS.mass, u]) (by simp [shiftRefs, rk_shift, LMS.mass, v])
  rw [e, h.shiftRefs_minimizer (h.neutral_mul ha hb) hs, h.shiftRefs_minimizer ha hs,
    h.shiftRefs_minimizer hb hs, D.G.shift_mul_shift] at k
  simp only [mul_add, Finset.sum_add_distrib] at k
  exact (shiftIso _ _).injective k

/-- Lorenz comparison from individual band estimates, for displacement z → w. -/
theorem tail_le (z w : D.Refs S A) {a b : ℝ} (ha' : a ∈ Set.Ioo 0 1)
    (hb : ∀ s, b ≤ gap (D.minimizer S w) (shift (D.minimizer S z) s) + s * a)
    {L : S.ι → ℝ}
    (hl : ∀ i (x y : D.G A) (ε : ℝ), 0 < ε → y ∈ Set.Icc x (shift x ε) →
      rk y - rk x = ε*a →
      let R := D.sunAt (S.site i)
      R.J y (w i) - R.J y (z i) - (R.J x (w i) - R.J x (z i)) ≤ ε * L i) :
    b ≤ ∑ i, S.w i * L i := by
  have := h.cone
  refine Cap.compare (h.solves ha hs w) (h.solves ha hs z) (changeObj w z)
    (by rwa [D.G.mass]) hb ?_
  intro x y ε he hy hr
  simp only [charge, lossSum, D.sunMap_J_eq, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hl i x y ε he hy hr) (hs.nonneg i)

theorem dist_le (z w : D.Refs S A) {d : S.ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ i (x y : D.G A),
      let R := D.sunAt (S.site i)
      R.J y (w i) - R.J y (z i) - (R.J x (w i) - R.J x (z i)) ≤ dist x y * d i) :
    dist (D.minimizer S z) (D.minimizer S w) ≤ ∑ i, S.w i * d i := by
  have := h.cone
  rw [dist_comm]
  refine (h.isHN ha hs w).dist_le (h.isHN ha hs z)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hs.nonneg i) (hd i)))
    (fun x => D.charge S w x - D.charge S z x) (fun _ => augCost_change ..) ?_
  intro y x
  rw [dist_comm, mul_comm]
  simp only [charge, lossSum, D.sunMap_J_eq, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (dist _ _)]
  exact mul_le_mul_of_nonneg_left (hl i x y) (hs.nonneg i)

end Sorted
end OAI.NumberTheory.Langlands.LMS.ArithSetup
