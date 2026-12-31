module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Continuity of a family of points

Helper for fc:O12:law.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open ArithmeticIntersections Set Filter Topology

/-- If all point coordinates are lower-semicontinuous at a parameter
and the point there is maximal, they are continuous at that parameter. -/
theorem continuousAt_of_maximal {R : Arith} [CompactSpace (Point R)]
    {E : Type*} [TopologicalSpace E] {f : E → Point R} {e : E}
    (hl : ∀ X, LowerSemicontinuousAt (fun a => f a X) e)
    (h : ∀ y, f e ≤ y → f e = y) : ContinuousAt f e := by
  refine le_nhds_of_unique_clusterPt (fun y hy => (h y ?_).symm)
  intro X
  by_contra! hX
  obtain ⟨t, hyt, htf⟩ := exists_between hX
  apply hy.frequently ((continuous_apply X).continuousAt.eventually (gt_mem_nhds hyt))
  exact eventually_map.mpr ((hl X t htf).mono fun _ ht => not_lt.mpr ht.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
