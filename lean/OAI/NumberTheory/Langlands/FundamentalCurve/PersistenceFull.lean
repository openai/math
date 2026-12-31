module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActNearest

/-! Persistence passes from individual stages to the completion. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower

theorem persistence_of_apis [LevelPersistenceAPI] [TowerPersistenceAPI]
    [TowerCompletionAPI] : PersistenceAPI where
  full := by
    intro B B' _ _ _ _ T _ _ m h hp
    let S := T.map B' m
    have : S.Valid := T.map_valid h hp
    let e := h.wireEmb
    change e.Carries T.D S.D
    have stage (q) : e.Carries (T.motion q).D (S.motion q).D := stage_carries q h hp
    have map : e.Maps T.D.sub S.D.sub := by
      intro X p hp
      rw [S.complete.completedBy.mem_iff]
      rw [T.complete.completedBy.mem_iff] at hp
      have hi := Isometry.of_dist_eq (e.dist_app (X := X))
      refine Set.MapsTo.closure ?_ hi.continuous hp
      exact fun _ ⟨q, hq⟩ => ⟨q, (stage q).maps hq⟩
    refine ⟨map, ?_⟩
    intro g X p hp
    apply metric_hausdorff_pair
    intro ε hε
    obtain ⟨x, ⟨q, hx⟩, hd⟩ := Metric.mem_closure_iff.mp
      ((T.complete.completedBy.mem_iff p).mp hp) _ hε
    have hx' := (T.complete.quotient q).sub_le hx
    refine ⟨S.D.eval g (e x), ?_, ?_⟩
    · rwa [S.D.eval_dist_eq g (map hp) (map hx'), e.dist_app]
    · have key : S.D.eval g (e x) = e (T.D.eval g x) := by
        rw [(T.complete.quotient q).eval g hx, (S.complete.quotient q).eval g ((stage q).maps hx)]
        exact (stage q).eval _ hx
      rwa [key, e.dist_app, T.D.eval_dist_eq g hp hx']
where
  metric_hausdorff_pair {X : Type} [MetricSpace X] {x y : X}
      (h : ∀ ε : ℝ, 0 < ε → ∃ z, dist x z < ε ∧ dist y z < ε) : x = y := by
    by_contra hne
    obtain ⟨z,hx,hy⟩ := h _ (half_pos (dist_pos.mpr hne))
    exact (dist_triangle_right x y z).not_gt ((add_lt_add hx hy).trans_eq (add_halves _))

end OAI.NumberTheory.Langlands.FundamentalCurve
