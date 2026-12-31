module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade.Sight
import Mathlib.Tactic.LinearCombination

/-!
# Tilting the detector

Pointwise normalizer excess under a tilt. Affines are denoted here by:

* `A` at the base,
* `P` at the primary root,
* `G` at a guard root (or the minimum across guards),
* `C` is the buttress, against which roots are buffered.

After clipping, the normalizer kernel sum splits into a main (head)
loss and one root rebate per root. We budget loss via strips
controlled by the two head affines only, not by the guards.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-- Fee tilt on base and clauses. -/
@[ext] structure Tilt where
  tax : ℝ
  gift : ℝ
  drop : ℝ
  wear : ℝ

namespace Tilt

instance : Zero Tilt := ⟨⟨0, 0, 0, 0⟩⟩

@[simp] theorem tax_zero : (0 : Tilt).tax = 0 := rfl
@[simp] theorem gift_zero : (0 : Tilt).gift = 0 := rfl
@[simp] theorem drop_zero : (0 : Tilt).drop = 0 := rfl
@[simp] theorem wear_zero : (0 : Tilt).wear = 0 := rfl

variable (t : Tilt)

structure Safe : Prop where
  wear : 0 ≤ t.wear
  tax : t.wear ≤ t.tax
  gift : 0 ≤ t.gift

theorem safe_zero : Safe 0 := ⟨le_rfl, le_rfl, le_rfl⟩

/-- Base. -/
def head (A : ℝ) := A - t.tax - t.drop

/-- Root getting bonus `b` (zero at primary). -/
def root (b G : ℝ) := G + b - t.drop

/-- Paid tap affine at the same clause. -/
def tap (b C : ℝ) := t.root b (C - t.wear)

def clause (b G C : ℝ) := max (t.root b G) (t.tap b C)

/-- Exposure when guard minimum is G. -/
def cover (A P G C : ℝ) :=
  min (min (t.head A) (t.clause 0 P C)) (t.clause t.gift G C)

/-- Head loss in the normalizer, pointwise. -/
def loss (A P G C : ℝ) := t.head A - t.cover A P G C

theorem clause_eq (b G C) : t.clause b G C = max G (C - t.wear) + b - t.drop := by
  rw [← max_add_add_right, ← max_sub_sub_right]; rfl

theorem cover_zero (A P G C) :
    (0 : Tilt).cover A P G C = min A (max C (min P G)) := by
  simp only [cover, clause_eq, head, gift_zero, wear_zero, drop_zero, tax_zero, sub_zero, add_zero]
  rw [min_assoc, ← max_min_distrib_right, max_comm _ C]

theorem loss_nonneg (A P G C) : 0 ≤ t.loss A P G C :=
  sub_nonneg.mpr (min_le_of_left_le (min_le_left ..))

theorem loss_zero (A P G C) :
    (0 : Tilt).loss A P G C = A - min A (max C (min P G)) := by
  simp only [loss, head, cover_zero, drop_zero, tax_zero, sub_zero]

variable {t}

theorem Safe.tax_nn (h : t.Safe) : 0 ≤ t.tax := h.wear.trans h.tax

theorem Safe.cover_lo (h : t.Safe) (A P G C : ℝ) :
    (0 : Tilt).cover A P G C - t.tax - t.drop ≤ t.cover A P G C := by
  unfold cover clause tap root head
  simp only [tax_zero, gift_zero, drop_zero, wear_zero, sub_zero, add_zero,
    ← min_sub_sub_right, ← max_sub_sub_right]
  exact min_le_min
    (min_le_min le_rfl
      (max_le_max (by linear_combination h.tax_nn)
        (by linear_combination h.tax)))
    (max_le_max (by linear_combination h.tax_nn + h.gift)
      (by linear_combination h.tax + h.gift))

private theorem cover_hi (h : t.Safe) (A P G C : ℝ) :
    t.cover A P G C ≤ (0 : Tilt).cover A P G C + t.gift - t.drop := by
  unfold cover clause tap root head
  simp only [tax_zero, gift_zero, drop_zero, wear_zero, sub_zero, add_zero,
    ← min_sub_sub_right, ← max_sub_sub_right, ← min_add_add_right, ← max_add_add_right]
  exact min_le_min
    (min_le_min (by linear_combination h.tax_nn + h.gift)
      (max_le_max (by linear_combination h.gift) (by linear_combination h.wear + h.gift)))
    (max_le_max le_rfl (by linear_combination h.wear))

/--
Decrease in head loss: to incur tax one needs the wide strip; to
spend any of the gift allowance, needs the narrow one.
-/
theorem Safe.loss (h : t.Safe) (A P G C : ℝ) :
    (0 : Tilt).loss A P G C - t.loss A P G C ≤
      (if C < A then t.tax else 0) + (if C < A ∧ C < P then t.gift else 0) := by
  by_cases ha : C < A
  swap
  · rw [loss_zero, min_eq_left ((not_lt.mp ha).trans (le_max_left ..)), sub_self]
    simpa [ha] using t.loss_nonneg A P G C
  simp only [ha, ↓reduceIte, true_and]
  unfold Tilt.loss head
  simp only [tax_zero, drop_zero, sub_zero]
  split
  · linear_combination cover_hi h A P G C
  · rename_i hp
    have hu : t.cover A P G C ≤ C - t.drop := by
      refine min_le_of_left_le (min_le_of_right_le ?_)
      rw [clause_eq, add_zero]
      exact sub_le_sub (max_le (not_lt.mp hp) (sub_le_self _ h.wear)) le_rfl
    rw [cover_zero, max_eq_left ((min_le_left ..).trans (not_lt.mp hp)), min_eq_right ha.le]
    linear_combination hu

variable (t)

def rebate (G C : ℝ) := max G (C - t.wear) - G

theorem rebate_eq (b G C) : t.clause b G C - t.root b G = t.rebate G C := by
  rw [t.clause_eq, root, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
  rfl

/-- Decrease in the root rebate is at most wear on its active set. -/
theorem rebate_bound (G C : ℝ) :
    (0 : Tilt).rebate G C - t.rebate G C ≤ if G < C then t.wear else 0 := by
  simp only [rebate, wear_zero, sub_zero]
  split
  · rename_i h
    rw [max_eq_right h.le]
    linear_combination le_max_right G (C - t.wear)
  · rename_i h
    rw [max_eq_left (not_lt.mp h)]
    linear_combination le_max_left G (C - t.wear)

end Tilt

namespace Blade

variable (b : Blade)

/-- Tilted detector profile with scale R. -/
def field (R : ℝ) (t : Tilt) (z : ℂ) (x : ℝ) :=
  t.cover (R * (b.F z - x)) (R * (b.G z - x)) (R * (b.θ * (b.rim z - x))) (R * b.wall x)

theorem field_zero {R : ℝ} (hR : 0 ≤ R) (z : ℂ) (x : ℝ) :
    b.field R 0 z x = R * b.eye z x := by
  rw [field, Tilt.cover_zero, eye, mul_min_of_nonneg _ _ hR,
    mul_max_of_nonneg _ _ hR, mul_min_of_nonneg _ _ hR]

end Blade

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
