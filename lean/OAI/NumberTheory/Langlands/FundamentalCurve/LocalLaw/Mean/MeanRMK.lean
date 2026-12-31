module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Representing a mean
-/

public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean

/-- Represent a mean on a compact space by a probability measure. -/
theorem exists_rmk {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (m : Mean X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f, Continuous f → ∫ x, f x ∂μ = m.expect f := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := {
    toFun := fun f => m.expect f
    map_add' := fun f g => m.expect_add f g
    map_smul' := fun a f => m.expect_const_mul a f
    monotone' := fun f g h => m.mono f.continuous g.continuous h }
  let μ := RealRMK.rieszMeasure Λ
  have eq (f) (hf : Continuous f) : ∫ x, f x ∂μ = m.expect f :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨f,hf⟩, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, inferInstance, eq⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.one_ne_top).mp
  simpa [integral_const, measureReal_def] using eq (fun _ => 1) continuous_const

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
