module

public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

namespace OAI

/-!
## Approximate neighbourhood retraction

A nonempty closed subspace of a metrizable space admits a (possibly discontinuous)
retraction continuous at *each point in the subspace*. Use a near-minimizer of distance.
-/

public section

open Set Topology Metric

namespace Yamabe.Cohomology.AlexanderSpanier

theorem exists_continuousAt_leftInverse
    {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {f : X → Y} (hf : IsClosedEmbedding f) :
    ∃ g : Y → X, Function.LeftInverse g f ∧ ∀ x : X, ContinuousAt g (f x) := by
  let := TopologicalSpace.metrizableSpaceMetric Y
  -- Pick g y near y if possible
  have h (y : Y) : ∃ x : X, dist y (f x) ≤ 2 * infDist y (range f) := by
    by_cases hy : y ∈ range f
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨x, (dist_self _).trans_le (mul_nonneg (by norm_num) infDist_nonneg)⟩
    · have hd := (hf.isClosed_range.notMem_iff_infDist_pos (range_nonempty f)).mp hy
      have hd' : infDist y (range f) < 2 * infDist y (range f) := by linarith
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (infDist_lt_iff (range_nonempty f)).mp hd'
      exact ⟨x, hx.le⟩
  choose g hg using h
  have he (y : Y) (x : X) : dist (f (g y)) (f x) ≤ 3 * dist y (f x) := by
    have hd : infDist y (range f) ≤ dist y (f x) :=
      infDist_le_dist_of_mem (mem_range_self x)
    refine (dist_triangle _ y _).trans ?_
    rw [dist_comm (f (g y))]
    linarith [hg y]
  have hl : Function.LeftInverse g f := by
    intro x
    apply hf.injective
    simpa using he (f x) x
  refine ⟨g, hl, fun x => hf.isInducing.continuousAt_iff.mpr ?_⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 3, by positivity, fun {y} hy => ?_⟩
  simp only [Function.comp_apply, hl x]
  exact (he y x).trans_lt (by linarith)

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
