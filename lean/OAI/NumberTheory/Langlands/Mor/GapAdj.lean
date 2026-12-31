module

public import OAI.NumberTheory.Langlands.Mor.QuotIsoRank
public import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Rank continuity along an arrow
-/

public section

namespace OAI.NumberTheory.Langlands.Mor.GapAdj

open Filter Topology
open scoped Ac

variable {C : Ac} [Abel C] {X Y : C} [Ranked (Sb X)] [Ranked (Sb Y)] {f : Mor X Y}
variable (h : f.GapAdj)
include h

theorem gap_push (S T : Sb X) : gap (f.push S) (f.push T) ≤ gap S T := by
  rw [h]
  exact gap_anti_right (push_le_iff.mp le_rfl) S

theorem gap_pull (S T : Sb Y) : gap (f.pull S) (f.pull T) ≤ gap S T := by
  rw [← h]
  exact gap_mono_left (push_le_iff.mpr le_rfl) T

variable [MetricSpace (Sb X)] [RankMetric (Sb X)]
variable [MetricSpace (Sb Y)] [RankMetric (Sb Y)]

theorem push : Continuous f.push := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun S T => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_rdist, dist_eq_rdist]
  exact add_le_add (h.gap_push ..) (h.gap_push ..)

theorem pull : Continuous f.pull := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun S T => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_rdist, dist_eq_rdist]
  exact add_le_add (h.gap_pull ..) (h.gap_pull ..)

attribute [local instance] RankMetric.topologicalLattice in
theorem quotIso_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : Sb X} {b : Sb Y} {A : ι → Sb X} {B : ι → Sb Y}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) (q : ∀ i, f.QuotIso (A i) (B i)) :
    f.QuotIso a b where
  pull := tendsto_nhds_unique (h.pull.continuousAt.tendsto.comp hb)
    (ha.congr fun i => (q i).pull.symm)
  range := tendsto_nhds_unique (tendsto_const_nhds.sup_nhds hb)
    (tendsto_const_nhds.congr fun i => (q i).range.symm)

end OAI.NumberTheory.Langlands.Mor.GapAdj
