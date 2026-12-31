module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Core
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Defs
public import OAI.NumberTheory.Langlands.TimeMode.Mode

/-!
# Weighted Fourier norm in cycle frequency units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Mode at cycle frequency t = -τ/(2π) where τ denotes ms frequency. -/
def mode (ρ : UDual K) (t : ℝ) : TimeMode K := (ρ, -(2 * Real.pi) * t)

def xi (ρ : UDual K) (t : ℝ) (z : TimeGroup K) : ρ.Space →L[ℂ] ρ.Space :=
  LinearMap.toContinuousLinearMap ((mode ρ t).act z)

def char (ρ : UDual K) (t : ℝ) (z : TimeGroup K) : ℂ :=
  (mode ρ t).char z / ρ.dim

variable [MeasurableSpace K]

def weight [Wave K] (ρ : UDual K) (t : ℝ) : ℝ≥0 :=
  Energy.wt (char ρ t)

variable [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]

def transform (f : TimeGroup K → ℂ) (ρ : UDual K) (t : ℝ) :
    ρ.Space →L[ℂ] ρ.Space :=
  ∫ z, f z • xi ρ t z⁻¹ ∂kappa K

/-- A_w functional. Frequency variable in cycles: dt replaces dτ/(2π). -/
def weightedGauge (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Wave K] : Gauge K :=
  fun f => ∑' ρ : UDual K,
    (ρ.dim : ℝ≥0∞) * ∫⁻ t, (weight ρ t : ℝ≥0∞) * eTraceNorm (transform f ρ t)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
