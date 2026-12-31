module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Sampling comparison in §28

Abstract criterion to be applied to the spectra for Q (indexed by compact types `i : ι`).
Conventions: frequencies in cycles, Fourier with negative sign. Thus use manuscript
frequency t = -2πu when sampling `𝓕 F u`, measure on u = pushforward of
`dν(t)/(2π)`. The uniform constants are essential.

Only need sampling for actual transforms of compact continuous functions (#Band).
Instead of vague convergence we use explicit Schwartz minorants; instead of Jensen and
Montel we use finite trigonometric multipliers artificially inserting zeros on a sparse
exceptional interval. For the second norm comparison of nuc:criterion we don't need
full algebra closure, just scalar time multipliers (via weighted convolution).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory
open scoped NNReal ENNReal ContDiff FourierTransform

/-- Vanishes outside closed time band. -/
def Inside {E : Type*} [Zero E] (T : ℝ) (f : ℝ → E) : Prop :=
  ∀ x, T < |x| → f x = 0

def Band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : ℝ) (f : ℝ → E) : Prop :=
  ∃ F : ℝ → E, Continuous F ∧ Inside T F ∧ 𝓕 F = f

variable {ι : Type*}

/-- The needed consequences of nuc:variation. -/
structure Moderate (w : ι → ℝ → ℝ≥0) : Prop where
  meas (i) : Measurable (w i)
  one_le (i t) : 1 ≤ w i t
  growth : ∃ C : ℝ≥0, ∀ i t u, w i t ≤ C * (1 + ‖t-u‖₊) * w i u
  diameter (M : ℝ≥0) : ∃ R : ℝ, ∀ i t u, w i t ≤ M → w i u ≤ M → |t-u| ≤ R

structure Weak (w : ι → ℝ → ℝ≥0) (ν : ι → Measure ℝ) : Prop where
  locally (i) : IsLocallyFiniteMeasure (ν i)
  int {h : ℝ → ℂ} : ContDiff ℝ ∞ h → HasCompactSupport h →
    ∀ i t, Integrable (fun u => 𝓕 h (u-t)) (ν i)
  asympt {h : ℝ → ℂ} : ContDiff ℝ ∞ h → HasCompactSupport h →
    ∃ C : ℝ, ∀ i t, ‖(∫ u, 𝓕 h (u-t) ∂(ν i)) - (w i t : ℂ) * h 0‖ ≤ C

def weightNorm {E : Type*} [SeminormedAddCommGroup E] (w : ℝ → ℝ≥0) (f : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ u, (w u : ℝ≥0∞) * ‖f u‖ₑ

structure Comparison (w : ι → ℝ → ℝ≥0) (ν : ι → Measure ℝ) : Prop where
  upper (T : ℝ) :
    ∃ C : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E},
      Band T f → (∫⁻ u, ‖f u‖ₑ ∂(ν i)) ≤ C * weightNorm (w i) f
  lower (T : ℝ) :
    ∃ C : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E},
      Band T f → weightNorm (w i) f ≤ C * ∫⁻ u, ‖f u‖ₑ ∂(ν i)
  mul (T : ℝ) {g : ℝ → ℂ} : ContDiff ℝ ∞ g →
    ∃ C : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {F : ℝ → E},
      Continuous F → Inside T F →
      weightNorm (w i) (𝓕 (fun x => g x • F x)) ≤ C * weightNorm (w i) (𝓕 F)

/-- Sampling comparison theorem. -/
def Theorem (ι : Type*) : Prop :=
  ∀ (w : ι → ℝ → ℝ≥0) (ν : ι → Measure ℝ), Moderate w → Weak w ν → Comparison w ν
