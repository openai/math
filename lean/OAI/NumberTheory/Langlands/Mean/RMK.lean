module

public import OAI.NumberTheory.Langlands.MeanBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Representing a mean on a compact space

Similar to `OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanRMK`, here for a mean on
all
bounded functions. Includes transporting invariance.
-/

public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Mean

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

/-- Represent a mean on continuous functions. -/
theorem exists_regular (m : Mean X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f, Continuous f → ∫ x, f x ∂μ = m f := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := {
    toFun := fun f => m f
    map_add' := fun f g => m.add f g
    map_smul' := fun a f => m.const_mul a f
    monotone' := fun f g h => m.mono
      (isCompact_range f.continuous).isBounded
      (isCompact_range g.continuous).isBounded h }
  let μ := RealRMK.rieszMeasure Λ
  have eq (f) (hf : Continuous f) : ∫ x, f x ∂μ = m f :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨f,hf⟩, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, inferInstance, eq⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.one_ne_top).mp
  simpa [integral_const, measureReal_def] using eq (fun _ => 1) continuous_const

theorem map_regular {m : Mean X} {μ : Measure X} [μ.Regular]
    (hm : ∀ f, Continuous f → ∫ x, f x ∂μ = m f) {T : X → X} (hT : Continuous T)
    (h : ∀ f, Continuous f → m (f ∘ T) = m f) :
    μ.map T = μ := by
  have : (μ.map T).InnerRegular := .map_of_continuous hT
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine (integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable).trans ?_
  exact (hm _ (f.continuous.comp hT)).trans
    ((h f f.continuous).trans (hm f f.continuous).symm)

end OAI.NumberTheory.Langlands.Mean
