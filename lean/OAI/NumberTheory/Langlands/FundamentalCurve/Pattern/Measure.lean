module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Hypo
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Integrating patterns. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X}

theorem measurable (a : Pattern X) : Measurable a.height :=
  a.upper.measurable

theorem integrable_of_finite (a : Pattern X) (h : μ a.carrier ≠ ∞) :
    Integrable a.height μ := by
  obtain ⟨C, -, k⟩ := a.bdd
  rw [← integrableOn_iff_integrable_of_support_subset a.support_subset]
  exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr h)
    a.measurable.aestronglyMeasurable C (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (a.nonneg _)]
      exact k x)

theorem lintegral_ne_top (a : Pattern X) (h : μ a.carrier ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (a x) ∂μ ≠ ∞ :=
  by
    rw [← ofReal_integral_eq_lintegral_ofReal (a.integrable_of_finite h)
      (Eventually.of_forall a.nonneg)]
    exact ENNReal.ofReal_ne_top

theorem integrable [IsFiniteMeasureOnCompacts μ] (a : Pattern X) :
    Integrable a.height μ :=
  a.integrable_of_finite a.isCompact.measure_lt_top.ne

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
