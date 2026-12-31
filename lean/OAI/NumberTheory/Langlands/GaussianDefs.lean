module

public import OAI.MeasureTheory.Langlands.ConvolutionOrZero
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian law tools — core definitions

Centered L² laws; `SquareChain` (iterated square roots under convolution);
`excTail` tail norm. Also `GaussianPair`, convenient for expressing threshold
and exponential tilt identities.

Used in P1 replication and later papers.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

/-- A centered probability law with finite second moment. -/
structure IsCenteredL2 (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  integrable_sq : Integrable (fun x ↦ x ^ 2) μ
  mean : ∫ x, x ∂μ = 0

/-- Iterated convolution square roots. -/
def SquareChain {X : Type*} [AddMonoid X] [MeasurableSpace X] (μ : ℕ → Measure X) : Prop :=
  ∀ n, μ n = convOrZero (μ (n + 1)) (μ (n + 1))

lemma squareChain_iff_of_prob {X : Type*} [AddMonoid X] [MeasurableSpace X]
    [MeasurableAdd₂ X] {μ : ℕ → Measure X} (hp : ∀ n, IsProbabilityMeasure (μ n)) :
    SquareChain μ ↔ ∀ n, μ n = μ (n + 1) ∗ μ (n + 1) := by
  simp only [SquareChain, convOrZero_eq_conv]

lemma SquareChain.conv_eq {X : Type*} [AddMonoid X] [MeasurableSpace X] [MeasurableAdd₂ X]
    {μ : ℕ → Measure X} (h : SquareChain μ) (n : ℕ) [SFinite (μ (n + 1))] :
    μ n = μ (n + 1) ∗ μ (n + 1) :=
  (h n).trans (convOrZero_eq_conv _)

/-- L² norm of excess magnitude over threshold `s`. -/
def excTail (μ : Measure ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (∫ x, (max (|x| - s) 0) ^ 2 ∂μ)

/-- Lindeberg tail condition for dyadic sums. -/
def DyadicTail (μ : ℕ → Measure ℝ) : Prop :=
  ∀ s > 0, Tendsto (fun n ↦ √(2 ^ n) * excTail (μ n) s) atTop (𝓝 0)

/-- A joint centered Gaussian law, with specified moments. -/
structure GaussianPair (μ : Measure (ℝ × ℝ)) (v w c : ℝ) : Prop where
  gaussian : IsGaussian μ
  mean_fst : ∫ x, x.1 ∂μ = 0
  mean_snd : ∫ x, x.2 ∂μ = 0
  sq_fst : ∫ x, x.1 ^ 2 ∂μ = v
  sq_snd : ∫ x, x.2 ^ 2 ∂μ = w
  cross : ∫ x, x.1 * x.2 ∂μ = c

end OAI.NumberTheory.Langlands
