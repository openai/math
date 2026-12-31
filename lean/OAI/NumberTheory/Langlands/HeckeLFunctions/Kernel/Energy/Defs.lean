module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder

/-! # The logarithmic weight -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy

open FundamentalCurve TimeGroup _root_.MeasureTheory Filter Set
open scoped NNReal ContDiff ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

abbrev x (z : TimeGroup K) : ℝ := z.1.toAdd

def near (K : Type) [Group K] : Set (TimeGroup K) := {z | |x z| < 1/2}

def cis (u : ℝ) : ℂ := Real.fourierChar u

/-- The logarithmic weight (§28). Input the **normalized character** on Z at
fixed type and frequency. Integrating against the wave Lévy measure `Ω` here is
equivalent to first integrating against normalized contact measures and then
in the place variable, by `WaveContact`. -/
def wt [Wave K] (p : TimeGroup K → ℂ) : ℝ≥0 :=
  (1 + ∫ z in near K, (1 - p z).re ∂Wave.omega K).toNNReal

structure Good (p : TimeGroup K → ℂ) : Prop where
  smooth : CylSmooth p
  norm_le (z) : ‖p z‖ ≤ 1
  one : p 1 = 1
  inv (z) : p z⁻¹ = conj (p z)

structure Estimates (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [Wave K] : Prop where
  real (p : TimeGroup K → ℂ) : Good p →
    (wt p : ℝ) = 1 + ∫ z in near K, (1 - p z).re ∂Wave.omega K
  int (p : TimeGroup K → ℂ) : Good p →
    IntegrableOn (fun z => 1 - p z) (near K) (Wave.omega K)
  response {h : ℝ → ℂ} : ContDiff ℝ ∞ h → HasCompactSupport h →
    ∃ C, ∀ (p : TimeGroup K → ℂ), Good p →
      ‖Wave.L K (fun z => h (x z) * p z) + wt p * h 0‖ ≤ C

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy
