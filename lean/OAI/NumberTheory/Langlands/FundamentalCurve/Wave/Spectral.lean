module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Pole
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Spectral wave laws
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

open MeasureTheory
open scoped ContDiff

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Spectral formula (wave) for irreducible compact types, including the basic
mass and growth bounds. The scalar multiplicity is 1 for the trivial type and
0 otherwise. -/
structure Spectral (D : (TimeGroup K → ℂ) → ℂ) (Z : UDual K → Measure ℝ) : Prop where
  bound (ρ : UDual K) : FrequencyBound (Z ρ)
  formula (ρ : UDual K) {h : ℝ → ℂ} : ContDiff ℝ ∞ h → HasCompactSupport h →
    D (fun z => h z.1.toAdd * ρ.char z.2) =
      ((1 : FRep ℂ K).homDim ρ.rep : ℂ) * (laplace h (1 / 2) + laplace h (-1 / 2)) -
        ∫ t, angFT h t ∂(Z ρ)

/-- Spectral formula including shifts (fieldidentity). -/
structure TimeSpectral (D : (TimeGroup K → ℂ) → ℂ)
    (Z : URep.Class (TimeGroup K) → Measure ℝ) : Prop where
  bound (X : URep.Class (TimeGroup K)) : FrequencyBound (Z X)
  formula (X : URep.Class (TimeGroup K)) {h : ℝ → ℂ} : ContDiff ℝ ∞ h →
    HasCompactSupport h →
    D (fun z => h z.1.toAdd * X.char z) = poleTerm X h - ∫ t, angFT h t ∂(Z X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
