module
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace OAI

/-!
# Dugundji extension theorem (metric to normed case)

Extension of a continuous map to a normed space from a closed subset of
a metric space. Use local selection with convex constraints on the open
complement; namely that each value lie in the convex hull of values from
the closed set on a suitable ball.
-/

public section
open Set Filter Topology Metric
namespace Yamabe.Manifolds

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set X} {f : X → E}

/-- Dugundji extension with range in the convex hull. -/
theorem dugundji_convex (hs : IsClosed s) (hne : s.Nonempty) (hf : ContinuousOn f s) :
    ∃ g, Continuous g ∧ EqOn g f s ∧ range g ⊆ convexHull ℝ (f '' s) := by
  classical
  let T (x : X) := convexHull ℝ (f '' (s ∩ closedBall x (2 * infDist x s)))
  have hloc (z : ↥(sᶜ)) : ∃ c : E, ∀ᶠ w in 𝓝 z, c ∈ T w.val := by
    have hpos : 0 < infDist z.val s := (hs.notMem_iff_infDist_pos hne).mp z.property
    obtain ⟨y, hy, hyz⟩ := (infDist_lt_iff hne).mp
      (show infDist z.val s < 2 * infDist z.val s from by linarith)
    refine ⟨f y, ?_⟩
    have hopen : IsOpen {w : ↥(sᶜ) | dist w.val y < 2 * infDist w.val s} :=
      isOpen_lt (continuous_subtype_val.dist continuous_const)
        (continuous_const.mul ((continuous_infDist_pt s).comp continuous_subtype_val))
    filter_upwards [hopen.mem_nhds (x := z) hyz] with w hw
    exact subset_convexHull _ _ ⟨y, ⟨hy, le_of_lt (lt_of_eq_of_lt (dist_comm y _) hw)⟩, rfl⟩
  obtain ⟨g₀, hg₀⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun w : ↥(sᶜ) => T w.val) (fun _ => convex_convexHull _ _) hloc
  let g (x : X) := if h : x ∈ s then f x else g₀ ⟨x, h⟩
  have heq : EqOn g f s := fun _ hx => dite_eq_left hx
  have hmem (x : X) : g x ∈ T x := by
    by_cases hx : x ∈ s
    · rw [heq hx]
      apply subset_convexHull
      exact ⟨x, ⟨hx, mem_closedBall_self (mul_nonneg zero_le_two infDist_nonneg)⟩, rfl⟩
    · unfold g
      rw [dite_eq_right hx]
      exact hg₀ ⟨x,hx⟩
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, heq, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · refine Metric.continuousAt_iff.mpr ?_
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
      refine ⟨δ / 3, by positivity, ?_⟩
      intro y hy
      rw [heq hx]
      apply convexHull_min ?_ (convex_ball (f x) ε) (hmem y)
      rintro _ ⟨z, ⟨hz,hzy⟩, rfl⟩
      apply h hz
      have : infDist y s ≤ dist y x := infDist_le_dist_of_mem hx
      linarith [dist_triangle z y x, mem_closedBall.mp hzy]
    · have hc : ContinuousOn g sᶜ := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have : (sᶜ).domRestrict g = ⇑g₀ := funext fun z => dite_eq_right z.property
        rw [this]
        exact g₀.continuous
      exact (hc x hx).continuousAt (hs.isOpen_compl.mem_nhds hx)
  · rintro _ ⟨x,rfl⟩
    exact convexHull_mono (image_mono inter_subset_left) (hmem x)

/-- Dugundji extension. -/
theorem dugundji (hs : IsClosed s) (hf : ContinuousOn f s) :
    ∃ g, Continuous g ∧ EqOn g f s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuous_const, eqOn_empty ..⟩
  obtain ⟨g,hg,hgf,-⟩ := dugundji_convex hs hne hf
  exact ⟨g,hg,hgf⟩

end Yamabe.Manifolds

end

end OAI
