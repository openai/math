module

public import OAI.NumberTheory.Langlands.OC.Mat.Tame
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Small local matrices

For literal local diagrams at a prime `p`, use coefficients in finite extensions of
`ℚ_[p]`. The extension must work on an ultrafilter-large set of indices at once,
not vary by index.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open Filter

variable (p : ℕ) [Fact p.Prime]

/-- The filter of sufficiently large finite extensions inside a chosen algebraic closure.
Say that finitely (or infinitely) many coefficients lie in a common finite extension via
`∀ᶠ E in stages p, ...`. -/
def stages : Filter (IntermediateField ℚ_[p] (QpBar p)) :=
  atTop.map fun S : Finset (QpBar p) ↦ IntermediateField.adjoin ℚ_[p] (S : Set _)

namespace Mat

variable {p} {s : Scale} {X Y : Space s}

/-- All coefficients (after restricting to a large set of indices) lie in a common finite
extension. -/
def Fixed (M : Mat X Y (QpBar p)) : Prop :=
  ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ y x, M i y x ∈ E

/-- Eligibility as a literal local map. -/
structure Small (M : Mat X Y (QpBar p)) : Prop extends M.Tame where
  fixed : M.Fixed

end Mat

end OAI.NumberTheory.Langlands.OC
