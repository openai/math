module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Height.HeightAPI

/-!
# Short tail for logarithmic height
-/

noncomputable section


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open Real _root_.Filter _root_.NumberField
open WeightMonodromy.LT

/-- Tail estimate for `height:thm:tail` (propagation route).
Use width 1 both sides of the center, with exponential gain. -/
@[expose] public def Fast : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p),
    FrobeniusFunction f → PolyHeight f →
    (∀ᶠ v : FinPlace ℚ in cofinite, IsIntegral ℤ (f v.aFrob)) →
    ∃ C : ℝ, ∃ c > 0, ∀ᶠ t in atTop,
      missingMass {v : FinPlace ℚ | weilHeight (f v.aFrob) ≤ C * log v.q} t 1 ≤ exp (-c * t)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
