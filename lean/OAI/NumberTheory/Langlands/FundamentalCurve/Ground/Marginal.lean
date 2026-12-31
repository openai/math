module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Far

/-! Positive-time marginal of contact (`fc:contact:scalar`). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open _root_.MeasureTheory
open scoped ENNReal

/-- Marginal density at infinity. We use only positive times. -/
def density (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.exp (-2 * x))⁻¹

/-- Positive time marginal tested against nonnegative measurable functions. -/
class Marginal (G : Ground) [G.Places] : Prop where
  finite {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, x ≤ 0 → f x = 0)
      {p χ} (hp : G.place χ = some p) :
    ∫⁻ d, f d.1.toAdd ∂G.contact χ =
      ∑' n : ℤ, ENNReal.ofReal (Real.log p.val) * f (n * Real.log p.val)
  infinite {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, x ≤ 0 → f x = 0)
      {χ} (hp : G.place χ = none) :
    ∫⁻ d, f d.1.toAdd ∂G.contact χ =
      ∫⁻ x, f x * density x

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
