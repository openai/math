module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Pivot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Static pivot identities

In both orientations the wired endpoint at zero slope, but with
temperature sign reversed, is opposite to the pivot. This gives the
usual nonnegative price test on an arbitrary screen after adjoining any
static state on the fresh wire.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Physics Fwd

namespace Climate.Valid

variable {S : Static} {C : Climate S} (h : C.Valid)
variable {W : Type} [Finite W] [CommRing W]
variable {A : Alphabet} {υ ι : Type} [Fintype υ] [Fintype ι]
variable (p : Port (GroupLab W υ) A)

include h

theorem cold_onRow {Y Z : Alphabet} [AddCommGroup Z] (p : Port Y A) (f : Y → Z)
    {t : ℝ} (ht : t ≤ 0) :
    C.tag (onRow p f) t = C.tag (.right _ _) t := by
  refine h.tag_eq_cold ht ?_
  intro x y
  rw [Port.orbit_right]
  constructor
  · intro h
    rw [← h]
    rfl
  · intro h
    change (x.1, y.2 + f (p.get y.1) - f (p.get x.1)) = y
    rw [h, add_sub_cancel_right]
    rfl

theorem hot_onCol {Y Z : Alphabet} [AddCommGroup Y] (p : Port Y A) (f : Z → Y)
    {t : ℝ} (ht : 0 ≤ t) :
    C.tag (onCol p f) t = C.tag (.right _ _) t :=
  h.tag_eq_hot ht fun _ _ ↦ Iff.rfl

theorem opposite_pivot (b : Ori) (r : υ → W) :
    C.tag (wire p b r) (-pole W b) = C.tag (.right _ _) (-pole W b) := by
  cases b <;> dsimp only [wire, pole]
  case low => exact h.cold_onRow _ _ (neg_nonpos.mpr (temp_nonneg W))
  case high => rw [neg_neg]; exact h.hot_onCol p _ (temp_nonneg W)

theorem opposite_stack (b : Ori) (r : ι → υ → W) :
    C.tag (stackPort p b r) (-pole W b) = C.tag (.right _ _) (-pole W b) := by
  cases b <;> dsimp only [stackPort, pole]
  case low => exact h.cold_onRow _ _ (neg_nonpos.mpr (temp_nonneg W))
  case high => rw [neg_neg]; exact h.hot_onCol p _ (temp_nonneg W)

theorem pivot_add_opposite (b : Ori) (r : υ → W) :
    pivot C p b r + C.tag (.right _ _) (-pole W b) = 0 := by
  rw [pivot, ← h.opposite_pivot p b r, ← h.tag_add, add_neg_cancel, h.tag_zero]

theorem stack_add_opposite (b : Ori) (r : ι → υ → W) :
    stack C p b r + C.tag (.right _ _) (-pole W b) = 0 := by
  rw [stack, ← h.opposite_stack p b r, ← h.tag_add, add_neg_cancel, h.tag_zero]

variable [Nontrivial W]

theorem pairing_pivot (b : Ori) (r : υ → W) :
    pairing (pivot C p b r) (pivot C p b r) = 1 := by
  rw [pivot, h.pairing_tag, ← sq]
  exact pole_sq_mul W b

theorem pairing_stack (b : Ori) (r : ι → υ → W) :
    pairing (stack C p b r) (stack C p b r) = Fintype.card ι := by
  rw [stack, h.pairing_tag, ← sq]
  exact pole_sq_mul_card_fun W b ι

theorem pairing_pivot_opposite (b : Ori) (r : υ → W) :
    pairing (pivot C p b r) (C.tag (.right _ _) (-pole W b)) = -1 := by
  rw [pivot, ← h.opposite_pivot p b r, h.pairing_tag, mul_neg, neg_mul, ← sq]
  exact congrArg Neg.neg (pole_sq_mul W b)

theorem pairing_stack_opposite (b : Ori) (r : ι → υ → W) :
    pairing (stack C p b r) (C.tag (.right _ _) (-pole W b)) = -(Fintype.card ι : ℝ) := by
  rw [stack, ← h.opposite_stack p b r, h.pairing_tag, mul_neg, neg_mul, ← sq]
  exact congrArg Neg.neg (pole_sq_mul_card_fun W b ι)

theorem pairing_pivot_stack (b : Ori) (r : ι → υ → W) (i : ι) :
    pairing (S.run (plug A (wireCoord W i)) (pivot C p b (r i))) (stack C p b r) = 1 := by
  rw [run_pivot_coord, ← tag_trans, stack, h.pairing_tag_trans, ← sq]
  exact pole_sq_mul W b

theorem pairing_stack_select {κ : Type} [Fintype κ] (b : Ori) (r : ι → υ → W)
    (e : κ ↪ ι) :
    pairing (S.run (plug A (wireSelect W e)) (stack C p b (r ∘ e))) (stack C p b r) =
      Fintype.card κ := by
  rw [run_stack_select, ← tag_trans, stack, h.pairing_tag_trans, ← sq]
  exact pole_sq_mul_card_fun W b κ

theorem pivot_singleton [Unique ι] (b : Ori) (r : ι → υ → W) (i : ι) :
    S.run (plug A (wireCoord W i)) (pivot C p b (r i)) = stack C p b r := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_eq, ← pairing_self, ← pairing_self,
    h.pairing_stack, h.pairing_pivot_stack, Fintype.card_unique, Nat.cast_one,
    run_pivot_coord, ← tag_trans, h.pairing_tag, ← sq]
  change pole W b ^ 2 * Real.log (Nat.card W) + _ - _ = _
  rw [pole_sq_mul]
  norm_num

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
