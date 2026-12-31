module

public import OAI.NumberTheory.Langlands.Jensen.TameCriteria
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian tameness -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Jensen

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

open ProbabilityTheory BLine

theorem ExpBound.gaussianReal (c : ℝ) {v : NNReal} {V : ℝ} (hv : ↑v ≤ V) :
    ExpBound (gaussianReal 0 v) c (2 * Real.exp (V * c ^ 2 / 2)) := by
  have m (c' : ℝ) : ∫ x, Real.exp (c' * x) ∂(ProbabilityTheory.gaussianReal 0 v) ≤
      Real.exp (V * c' ^ 2 / 2) := by
    change mgf id _ _ ≤ _
    rw [mgf_gaussianReal HasLaw.id, zero_mul, zero_add]
    gcongr
  rw [two_mul]
  exact ExpBound.of_pair (integrable_exp_mul_gaussianReal _)
    (integrable_exp_mul_gaussianReal _) (m c) (by simpa using m (-c))

theorem TameOn.of_gaussian {U : Set (BLine K)} {x : K → S A}
    (hc : ∀ z, pt z ∈ U → ContinuousAt x z)
    (ht : ∀ p ∈ U, ∃ B, ∀ᶠ z in p.cn, dist (x z) 0 ≤ B ∧
      displacement 0 (x z) = gaussianReal 0 (dist (x z) 0 ^ 2).toNNReal) :
    TameOn U x := by
  refine .of_moments hc (fun p hp c _ ↦ ?_)
  obtain ⟨B,h⟩ := ht p hp
  use 2 * Real.exp (B ^ 2 * c ^ 2 / 2)
  filter_upwards [h] with z hz
  rw [hz.2]
  apply ExpBound.gaussianReal
  simpa [Real.coe_toNNReal _ (sq_nonneg _)] using pow_le_pow_left₀ dist_nonneg hz.1 2

theorem UniformTameOn.of_gaussian {U : Set (BLine K)} {E : Type*} {S' : E → LMS C}
    {x : (e : E) → K → S' e A}
    (hc : ∀ z, pt z ∈ U → ∀ δ > 0, ∀ᶠ y in 𝓝 z, ∀ e, dist (x e z) (x e y) < δ)
    (ht : ∀ p ∈ U, ∃ B, ∀ᶠ z in p.cn, ∀ e, dist (x e z) 0 ≤ B ∧
      displacement 0 (x e z) = gaussianReal 0 (dist (x e z) 0 ^ 2).toNNReal) :
    UniformTameOn U x := by
  refine .of_moments hc (fun p hp c _ ↦ ?_)
  obtain ⟨B,h⟩ := ht p hp
  use 2 * Real.exp (B ^ 2 * c ^ 2 / 2)
  filter_upwards [h] with z hz
  intro e
  rw [(hz e).2]
  apply ExpBound.gaussianReal
  simpa [Real.coe_toNNReal _ (sq_nonneg _)] using pow_le_pow_left₀ dist_nonneg (hz e).1 2

end OAI.NumberTheory.Langlands.Jensen
