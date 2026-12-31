module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.PolyHeight
public import OAI.NumberTheory.Langlands.SampleSet
public import OAI.NumberTheory.Langlands.WDSize

/-!
# First-trace height bound on a thick sample (statement)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open _root_.Filter

/-- LT:cor:class-height, reporting archimedean and Weil bounds simultaneously. -/
def Height : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p),
    FrobeniusFunction f → PolyHeight f →
    (∀ᶠ v : FinPlace ℚ in cofinite, IsIntegral ℤ (f v.aFrob)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ S : Set (FinPlace ℚ),
      (∀ v ∈ S, AllNormLe (f v.aFrob) ((v.q : ℝ) ^ C) ∧
        weilHeight (f v.aFrob) ≤ C * Real.log v.q) ∧
      ∀ R > 0, ∀ A : ℝ, ∀ᶠ t in atTop, missingMass S t R ≤ t ^ (-A)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
