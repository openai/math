module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong
public import OAI.NumberTheory.Langlands.LMS.Solar.SunBridge
import OAI.NumberTheory.Langlands.BTMetric.Projection
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EN.RefSpec

/-!
# Supermodularity extends to augmented costs

Any sum of scalar rewards (here supermodularity defects of individual
charges) for a budgeted list is controlled by one for a base list.
The generic-site defect is nonpositive already.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup
open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type}

private theorem neg_adj (a : EReal) (x : ℝ) : -(a - ↑x) = -a + ↑x :=
  EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private theorem defect_iff (a b c d : EReal) (x y z w : ℝ) :
    -(a-↑x) + -(b-↑y) ≤ -(c-↑z) + -(d-↑w) ↔
      (-a + -b) + ↑(x + y - (z + w)) ≤ -c + -d := by
  simp only [neg_adj]
  conv_rhs =>
    rw [← (EReal.addLECancellable_coe (z + w)).add_le_add_iff_right,
      add_assoc, ← EReal.coe_add, sub_add_cancel, EReal.coe_add, EReal.coe_add]
  rw [add_add_add_comm (-a) (↑x), add_add_add_comm (-c) (↑z)]

namespace Degrees

variable {D : ArithSetup C V} {A : Row C} {s : RefSpec V} (h : D.Degrees A)
include h

theorem supermod (hs : s.Valid D.wt) (z : D.Refs s A) :
    Supermodular (fun x => -D.cost s z x) := by
  let := h.cone
  intro x y
  let f (p : RefSite V) (r : D.system p A) :=
    let j := (D.sunMap A p).J
    j x r + j y r - (j (x ⊔ y) r + j (x ⊓ y) r)

  have hf (r : D.G A) : f .gen r ≤ 0 := by
    have he (u : D.G A) : (D.sunMap A .gen).J u r = pairing u r :=
      SunMap.J_id ..
    simpa only [f, he, sub_nonpos] using BTMetric.pairing_supermod_left x y r
  obtain ⟨t,r,hle⟩ := hs.sum_le z f hf
  simp only [f, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hle
  have hb := h.base t r x y
  simp only [baseCost, defect_iff] at hb
  simp only [ArithSetup.cost, augCost, defect_iff]
  exact le_trans (add_le_add le_rfl (EReal.coe_le_coe hle)) hb

theorem cost_shift [JTheory.{0}] (z : D.Refs s A) (x : D.G A) (t : ℝ) :
    D.cost s z (shift x t) = D.cost s z x - ↑(t * ∑ i, s.w i * rk (z i)) := by
  let := h.cone
  have j (i) : (D.sunMap A (s.site i)).J (shift x t) (z i) =
      (D.sunMap A (s.site i)).J x (z i) + t * rk (z i) := by
    rw [ArithSetup.sunMap, Solar.sunMap_J, Solar.sunMap_J]
    exact (D.sunAt _).laws.J_shift_left ..
  have eq : lossSum (D.sunMap A) s z (shift x t) =
      lossSum (D.sunMap A) s z x + t * ∑ i, s.w i * rk (z i) := by
    rw [Finset.mul_sum]
    simp only [lossSum, j, mul_add, Finset.sum_add_distrib, mul_left_comm t]
  unfold ArithSetup.cost augCost
  rw [h.height_shift, eq]
  simp only [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, neg_add]

end Degrees
end OAI.NumberTheory.Langlands.LMS.ArithSetup
