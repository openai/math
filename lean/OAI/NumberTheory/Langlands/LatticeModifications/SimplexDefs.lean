module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Simplices of orders

Notation for Paper 4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {ι : Type*} [Fintype ι]

/-- The simplex appearing in box:volume. The convention at the upper end is
strict, in accordance with using left derivatives of pressure. -/
def simplex (v : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {g | 0 ≤ g ∧ v ⬝ᵥ g < b}

theorem mem_simplex {v g : ι → ℝ} {b : ℝ} :
    g ∈ simplex v b ↔ 0 ≤ g ∧ v ⬝ᵥ g < b := Iff.rfl

/-- Simplex volume formula (requires `∀ i, 0 < v i`). -/
def simplexVol (v : ι → ℝ) (b : ℝ) : ℝ :=
  let d := Fintype.card ι
  if b ≤ 0 then 0 else b ^ d / d.factorial / ∏ i, v i

/-- Integral `∫_{g≥0} max (b - v·g) 0` at positive `v`. -/
def simplexCall (v : ι → ℝ) (b : ℝ) : ℝ :=
  let d := Fintype.card ι
  max b 0 ^ (d + 1) / (d + 1).factorial / ∏ i, v i

end OAI.NumberTheory.Langlands.LatticeModifications
