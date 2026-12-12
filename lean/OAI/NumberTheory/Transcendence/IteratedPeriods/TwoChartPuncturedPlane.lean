module

public import Mathlib.Analysis.Complex.Basic

/-!
# A two-chart punctured plane

The two open charts cover the complex plane off finitely many points.
The first contains a collar about the unit disk. Each point of the overlap
has one of three locally constant transition tags.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Metric
open scoped Topology

/-- Two open charts with locally constant transition labels. -/
structure TwoChartPuncturedPlane where
  radius : ℝ
  two_le_radius : 2 ≤ radius
  chart : Bool → Set ℂ
  isOpen_chart (i : Bool) : IsOpen (chart i)
  finite_compl_chart_union : ((chart true ∪ chart false)ᶜ).Finite
  closedBall_subset_chart : closedBall 0 (2 * radius) ⊆ chart true
  overlapTag : ℂ → Fin 3
  eventuallyEq_overlapTag :
    ∀ z ∈ chart true, z ∈ chart false → ∀ᶠ w in 𝓝 z, overlapTag w = overlapTag z

/-- The domain covered by the two charts. -/
def TwoChartPuncturedPlane.chartUnion (D : TwoChartPuncturedPlane) : Set ℂ :=
  D.chart true ∪ D.chart false

/-- The part of a chart outside the closed unit disk. -/
def TwoChartPuncturedPlane.puncturedChart (D : TwoChartPuncturedPlane) (i : Bool) : Set ℂ :=
  D.chart i ∩ {z | 1 < ‖z‖}

end OAI.NumberTheory.Transcendence.IteratedPeriods
