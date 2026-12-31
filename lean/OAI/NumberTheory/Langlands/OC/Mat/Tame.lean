module

public import OAI.NumberTheory.Langlands.OC.Mat
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Local norm bounds on coordinate-scale matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC.Mat

open Filter

variable {s : Scale} {X Y : Space s} {R : Type} [Norm R]

/-- Normalized log-size upper bound, using entrywise maximum norm. -/
def AtMost (M : Mat X Y R) (c : ℝ) : Prop :=
  ∀ r : ℝ, c < r → ∀ᶠ i in s.U, ∀ y x, ‖M i y x‖ ≤ Real.exp (r * s.K i)

/-- Equal grade and bounded normalized log size. -/
structure Tame (M : Mat X Y R) : Prop where
  grade : X.grade = Y.grade
  bound : ∃ c : ℝ, M.AtMost c

end OAI.NumberTheory.Langlands.OC.Mat
