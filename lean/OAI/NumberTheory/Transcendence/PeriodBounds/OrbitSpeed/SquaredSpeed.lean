module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Squared speed

A triviality (continuity and arithmetic of square root),
for reading other formulas (notably C.27 and the matrix versions).
See also `Formula.rate` in Cabin; same calculation.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter
open scoped Topology ENNReal

theorem squaredSpeed {X : Type*} [PseudoMetricSpace X] {f g : ℝ → X} {q : ℝ}
    (hq : 0 ≤ q)
    (h : Tendsto (fun t => dist (f t) (g t) ^ 2 / t ^ 2) (𝓝[≠] 0) (𝓝 q)) :
    Tendsto (fun t => dist (f t) (g t) / |t|) (𝓝[≠] 0) (𝓝 √q) ∧
    0 ≤ √q ∧ (√q)^2 = q ∧
    (∀ b : ℝ, b ^ 2 ≤ q → b ≤ √q) ∧
    (∀ v : ℝ≥0∞,
      Tendsto (fun t => ENNReal.ofReal (dist (f t) (g t) / |t|)) (𝓝[≠] 0) (𝓝 v) →
      v = ENNReal.ofReal √q) := by
  have e : Tendsto (fun t => dist (f t) (g t) / |t|) (𝓝[≠] 0) (𝓝 √q) := by
    simpa [Real.sqrt_div, Real.sqrt_sq_eq_abs] using h.sqrt
  exact ⟨e, Real.sqrt_nonneg _, Real.sq_sqrt hq, fun _ => Real.le_sqrt_of_sq_le,
    fun _ hv => tendsto_nhds_unique hv (ENNReal.tendsto_ofReal e)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
