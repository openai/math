module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground

/-! Basic properties of the contact measures, at compact-place points. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open _root_.MeasureTheory Topology TimeGroup
open scoped ENNReal

/-- Basic properties of contact measures used in binary operator closure. -/
class LambdaRules (G : Ground) : Prop where
  zero (χ) : G.contact χ {1} = 0
  finite (χ) {s : Set G.Z} : IsCompact s → 1 ∉ s → G.contact χ s ≠ ∞
  conj (χ) (z : G.Z) : (G.contact χ).map (fun d => z * d / z) = G.contact (z • χ)
  symmetry (χ) {f : G.Z → ℝ≥0∞} : Measurable f →
    ∫⁻ d, ENNReal.ofReal (scale d⁻¹) * f d⁻¹ ∂G.contact χ =
      ∫⁻ d, f d ∂G.contact χ
  fixes (χ) : ∀ᵐ d ∂G.contact χ, d • χ = χ
  positive {χ : G.Pt} {d : G.Z} {s} :
    d • χ = χ → d ≠ 1 → s ∈ 𝓝 d → G.contact χ s ≠ 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
