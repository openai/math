module

public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

namespace OAI

/-!
# A localized Sobolev inequality marker

Used for energy localization on ramp regions of the metric construction.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Yamabe.Localization
open Yamabe.Manifolds

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X]

/-- Sobolev inequality localized by `r`.

We usually only require a nontrivial `r` in the pure exactly-calibrated closed problem.
`e` is a convenient majorant for the energy density.
-/
def TransitionSobolev (g : Riemannian X) (r : X → ℝ) (K : ℝ) : Prop :=
  ∀ f e : X → ℝ, Smooth 1 f → Continuous e →
    (∀ x, f x ^ 2 ≤ e x ∧ ∀ v, (diff f x v)^2 ≤ g x v v * e x) →
    (∫ x, r x * f x ^ 4 ∂g.volumeMeasure) ≤ K * (∫ x, e x ∂g.volumeMeasure)^2

omit [FiniteDimensional ℝ E] in
lemma TransitionSobolev.mono {g : Riemannian X} {r : X → ℝ} {K L : ℝ}
    (h : TransitionSobolev g r K) (hle : K ≤ L) :
    TransitionSobolev g r L :=
  fun f e hf he hd ↦ (h f e hf he hd).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

omit [FiniteDimensional ℝ E] in
lemma TransitionSobolev.zero {g : Riemannian X} {K : ℝ} (hK : 0 ≤ K) : TransitionSobolev g 0 K := by
  intro f e _ _ _
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact mul_nonneg hK (sq_nonneg _)

/-- The bad-torsion region `largeTorsion` lies in the union of a region of small volume (marker `b`, suitably
small volume) and transition region (marker `r`, suitably good Sobolev constant).
-/
structure TransitionBounds (g : Riemannian X) (largeTorsion : Set X) (R D maxDepth ε : ℝ) (b r : X → ℝ) :
    Prop where
  b_meas : Measurable b
  b_mem : ∀ x, b x ∈ Icc 0 1
  r_meas : Measurable r
  r_mem : ∀ x, r x ∈ Icc 0 1
  cover : ∀ x ∈ largeTorsion, b x = 1 ∨ r x = 1
  cost : (∫ x, b x ∂g.volumeMeasure) ≤ Real.exp (-ε*R) * Real.exp (-D*R)
  sobolev : TransitionSobolev g r (Real.exp (-ε*R) / Real.exp (-D*R))
  initial : D = maxDepth → b = 0
  terminal : D ≤ 1.99 → r = 0

def HasTransitionBounds (g : Riemannian X) (largeTorsion : Set X) (R D maxDepth ε : ℝ) : Prop :=
  ∃ b r, TransitionBounds g largeTorsion R D maxDepth ε b r

end Yamabe.Localization

end

end

end OAI
