module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Real law definitions

Use finite `Measure ℝ`; quantile ranks in **raw** mass units, both versions left continuous on
the open rank interval. Increasing `quantile`; decreasing `qdown`; `lorenz` uses upper quantiles.

* `ConvexOrder μ ν`: μ is less spread. Includes finiteness and first moment.
* `wDist p μ ν`: for same mass, Wasserstein distance by quantile coupling.
* `WLaw p`: bundled measures for using Wasserstein as metric space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.Probability.Langlands

/-- Integrated upward hinge, or call price. -/
def callPayoff (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (x - t) 0 ∂μ

/-- Convex order on finite measures of finite first moment, using calls as tests. -/
structure ConvexOrder (μ ν : Measure ℝ) : Prop where
  finite_left : IsFiniteMeasure μ
  finite_right : IsFiniteMeasure ν
  integrable_left : Integrable id μ
  integrable_right : Integrable id ν
  mass : μ.real univ = ν.real univ
  mean : (∫ x, x ∂μ) = ∫ x, x ∂ν
  call_le : ∀ t, callPayoff μ t ≤ callPayoff ν t

open Classical in
/-- Increasing left-continuous quantile at a rank in the **open** interval of masses.
Zero elsewhere. -/
def quantile (μ : Measure ℝ) (r : ℝ) : ℝ :=
  if r ∈ Ioo 0 (μ.real univ) then sInf {t | r ≤ μ.real (Iic t)} else 0

/-- Decreasing left-continuous quantile at a rank in the **open** interval of masses.
Zero elsewhere. -/
def qdown (μ : Measure ℝ) (r : ℝ) : ℝ :=
  - quantile (μ.map Neg.neg) r

/-- Integrated **upper** quantile, from rank 0 to r. Constant extension. -/
def lorenz (μ : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioo 0 r, qdown μ s

/-- Wasserstein distance using quantiles, intended for two finite measures of the same mass,
finite pth moment and 1 ≤ p. For varying masses this is the pseudodistance between
zero-extended increasing quantiles; use this together with the mass difference. -/
def wDist (p : ℝ≥0∞) (μ ν : Measure ℝ) : ℝ :=
  lpNorm (fun r ↦ quantile μ r - quantile ν r) p volume

/-- Finite measures on ℝ of finite pth moment. For 1 ≤ p this carries a metric:
max of mass difference and `wDist`. -/
@[ext]
structure WLaw (p : ℝ≥0∞) where
  toMeasure : Measure ℝ
  finite : IsFiniteMeasure toMeasure
  memLp : MemLp id p toMeasure

instance (p : ℝ≥0∞) : CoeOut (WLaw p) (Measure ℝ) := ⟨WLaw.toMeasure⟩

attribute [instance] WLaw.finite

end OAI.Probability.Langlands
