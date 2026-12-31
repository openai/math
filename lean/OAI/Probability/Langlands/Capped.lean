module

public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Capped laws; the heat formula

`Capped μ`: a finite real law with bounded upper support. No assumption on the
integrability of the negative part. The API uses `callPayoff`; it can never
detect missing mass at negative infinity.

`thermal μ d`: the heat formula at duration `d` (also called temperature), for
nonnegative d. At d=0 uses the top of the support.

API proofs: CappedBasic, Thermal.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open MeasureTheory Real

/-- A finite measure supported below some threshold. -/
structure Capped (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  cap : ∃ c, μ (Set.Ioi c) = 0

/-- Exponential moment at inverse temperature. Used at `0 < d`. -/
def thermalZ (μ : Measure ℝ) (d : ℝ) : ℝ :=
  ∫ x : ℝ, exp (x / d) ∂μ

/-- Heat formula, with value minus infinity at the zero measure. -/
def thermal (μ : Measure ℝ) (d : ℝ) : WithBot ℝ :=
  if d = 0 then sSup ((↑) '' {x : ℝ | 0 < callPayoff μ x})
  else if thermalZ μ d = 0 then ⊥
  else ↑(d * Real.log (thermalZ μ d))

end OAI.Probability.Langlands
