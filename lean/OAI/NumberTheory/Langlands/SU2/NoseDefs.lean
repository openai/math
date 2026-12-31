module

public import OAI.NumberTheory.Langlands.SU2.Sym
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Evaluating strings on SU(2)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.SU2

/-- Highest-weight time displacement of a string. -/
def tip (t : ℝ) (j : ℕ) : ℝ :=
  Real.exp (j / 2 * t)

/-- Total displacement sum. -/
def row (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), Real.exp ((j / 2 - i) * t)

def ratio (t : ℝ) (j : ℕ) : ℝ :=
  tip t j / row t j

/-- Evaluate a linear combination of characters. Not canonical off-span. -/
def evaluate (f : ℕ → ℝ) : (SU2 → ℝ) →ₗ[ℝ] ℝ :=
  Classical.epsilon (fun L => ∀ j, L (fun x => ((sym j).char x).re) = f j)

/-- Evaluate highest-weight part. -/
def nose (t : ℝ) := evaluate (tip t)

/-- Evaluate full string. -/
def body (t : ℝ) := evaluate (row t)

end OAI.NumberTheory.Langlands.SU2
