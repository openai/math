module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Analytic

/-!
# Output of analytic step
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open MeasureTheory Filter

structure AnalyticResult : Prop where
  upper : AnalyticUpper
  zero {f : ℝ → ℂ} : Continuous f →
    (∀ᶠ z in comap Complex.re atTop,
      Integrable (fun x => f x * Complex.exp (z * x)) ∧
      (∫ x, f x * Complex.exp (z * x)) = 0) →
    ∀ a, energy f a = 0

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
