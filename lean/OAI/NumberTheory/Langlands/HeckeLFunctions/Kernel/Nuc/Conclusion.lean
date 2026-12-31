module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Weight
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.NuclearRule
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.GraphNorm

/-!
# Packaged nuclear criterion and trace statements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

structure FourierLaw (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K] :
    Prop where
  formula (ρ : UDual K) (t) :
    (weight ρ t : ℝ≥0∞) =
      1 + ∫⁻ x, (∫⁻ z in Energy.near K, ENNReal.ofReal (1 - (char ρ t z).re)
        ∂x.symContact) ∂placeMeasure K
  measurable (ρ : UDual K) : Measurable (weight ρ)
  add {f g : TimeGroup K → ℂ} : Test f → Test g →
    weightedGauge K (f + g) ≤ weightedGauge K f + weightedGauge K g
  smul {f : TimeGroup K → ℂ} : Test f → ∀ c : ℂ,
    weightedGauge K (c • f) = ‖c‖ₑ * weightedGauge K f

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K]

/-- Nuclear theorem: criterion (`price`) including the profile norm comparison,
and trace extension (`paid`). -/
structure Conclusion (H : Harmonic K) : Prop where
  fourier : FourierLaw K
  price : Price H (weightedGauge K)
  paid : Paid H
  collapse (T : ℝ) : ∃ c : ℝ≥0, ∀ b : nuclearGraphs H, Box T b.val →
    ‖paid.collapse b‖ₑ ≤ c * weightedGauge K b.val

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
