module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Selector

/-!
# Static directions for pivots

A pivot may use either orientation:
* low: reveal the wire from the active row plus fresh Z;
* high: hide (cool) the column consisting of the active vector and fresh pivot 1.

The direction is measured at unit variance (one per wire in a stack).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Fwd

/-- Temperature unit. -/
def temp (W : Type) : ℝ := (Real.sqrt (Real.log (Nat.card W)))⁻¹

def pole (W : Type) : Ori → ℝ
  | .low => temp W
  | .high => -temp W

variable {S : Static} (C : Climate S)
variable {W : Type} [Finite W] [CommRing W]
variable {A : Alphabet} {υ ι : Type} [Fintype υ] [Fintype ι]
variable (p : Port (GroupLab W υ) A)

/-- Static pivot direction. -/
def pivot (b : Ori) (r : υ → W) : S.Flag (A.prod (WordLab W)) :=
  C.tag (wire p b r) (pole W b)

/-- Joint stack pivot direction. -/
def stack (b : Ori) (r : ι → υ → W) : S.Flag (A.prod (GroupLab W ι)) :=
  C.tag (stackPort p b r) (pole W b)

@[simp] theorem pivot_zero (b : Ori) :
    pivot C p b 0 = C.tag (.right _ _) (pole W b) := by
  rw [pivot, wire_zero]

@[simp] theorem stack_zero (b : Ori) :
    stack C p b (0 : ι → υ → W) = C.tag (.right _ _) (pole W b) := by
  rw [stack, stackPort_zero]

theorem pivot_trans {B : Alphabet} (q : Port A B) (b : Ori) (r : υ → W) :
    pivot C (p.trans q) b r = S.run (q.prod (.refl _)) (pivot C p b r) := by
  rw [pivot, pivot, wire_trans, Climate.tag_trans]

theorem stack_trans {B : Alphabet} (q : Port A B) (b : Ori) (r : ι → υ → W) :
    stack C (p.trans q) b r = S.run (q.prod (.refl _)) (stack C p b r) := by
  rw [stack, stack, stackPort_trans, Climate.tag_trans]

theorem run_pivot_coord (b : Ori) (r : ι → υ → W) (i : ι) :
    S.run (plug A (wireCoord W i)) (pivot C p b (r i)) =
      S.run (stackPort p b r) (C.tag (wireCoord W i) (pole W b)) := by
  rw [pivot, ← Climate.tag_trans, ← coord_stackPort, Climate.tag_trans]

theorem run_stack_select {κ : Type} [Fintype κ] (b : Ori) (r : ι → υ → W) (e : κ ↪ ι) :
    S.run (plug A (wireSelect W e)) (stack C p b (r ∘ e)) =
      S.run (stackPort p b r) (C.tag (wireSelect W e) (pole W b)) := by
  rw [stack, ← Climate.tag_trans, ← select_stackPort, Climate.tag_trans]

theorem temp_nonneg (W : Type) : 0 ≤ temp W := by unfold temp; positivity

@[simp] theorem abs_pole (W : Type) (b : Ori) : |pole W b| = temp W := by
  cases b <;> simp [pole, abs_of_nonneg (temp_nonneg _)]

theorem log_card_pos (W : Type) [Finite W] [Nontrivial W] :
    0 < Real.log (Nat.card W) :=
  Real.log_pos (by exact_mod_cast Finite.one_lt_card)

theorem temp_pos (W : Type) [Finite W] [Nontrivial W] : 0 < temp W :=
  inv_pos.mpr (Real.sqrt_pos_of_pos (log_card_pos W))

theorem temp_sq_mul (W : Type) [Finite W] [Nontrivial W] :
    temp W ^ 2 * Real.log (Nat.card W) = 1 := by
  rw [temp, inv_pow, Real.sq_sqrt (log_card_pos W).le, inv_mul_cancel₀ (log_card_pos W).ne']

theorem pole_sq_mul (W : Type) [Finite W] [Nontrivial W] (b : Ori) :
    pole W b ^ 2 * Real.log (Nat.card W) = 1 := by
  rw [← sq_abs, abs_pole, temp_sq_mul]

theorem temp_sq_mul_card_fun (W : Type) [Finite W] [Nontrivial W] (ι : Type) [Fintype ι] :
    temp W ^ 2 * Real.log (Nat.card (ι → W)) = Fintype.card ι := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), Nat.cast_pow, Real.log_pow,
    mul_left_comm, temp_sq_mul, mul_one]

theorem pole_sq_mul_card_fun (W : Type) [Finite W] [Nontrivial W] (b : Ori)
    (ι : Type) [Fintype ι] :
    pole W b ^ 2 * Real.log (Nat.card (ι → W)) = Fintype.card ι := by
  rw [← sq_abs, abs_pole, temp_sq_mul_card_fun]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
