module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Weighted energies for scalar coefficients and waves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open MeasureTheory
open scoped ENNReal

/-- Weighted L² energy of a scalar coefficient. -/
def lineEnergy (f : ℝ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (p*x))

/-- Weighted L² mass of a wave. -/
def mass {G : Type} [MeasurableSpace G] (μ : Measure G) (f : ℝ → G → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ h, ‖f x h‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (p*x)) ∂μ

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
