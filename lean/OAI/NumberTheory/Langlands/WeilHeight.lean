module

public import Mathlib.NumberTheory.Height.NumberField

/-!
# Absolute logarithmic height

We use the height with the sup norm at **all** places. Normalized by dividing by
field degree, so as to be independent of ambient number field.

This file contains the definition (for tuples of algebraic numbers in any ambient
field of characteristic zero), using Mathlib's relative height in the generated field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [CharZero K] {ι : Type*}

/-- Absolute logarithmic projective height of a **finite** tuple of **algebraic**
numbers (`0` for the zero tuple). Returns `0` also if any entry is transcendental;
no guarantee about infinite tuples. -/
def projHeight (x : ι → K) : ℝ := by
  classical
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let y : ι → L := fun i =>
    ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  exact if _ : NumberField L then Height.logHeight y / Module.finrank ℚ L else 0

/-- Absolute logarithmic height of an algebraic number (`0` if transcendental). -/
def weilHeight (x : K) : ℝ :=
  projHeight ![x, 1]

end OAI.NumberTheory.Langlands
