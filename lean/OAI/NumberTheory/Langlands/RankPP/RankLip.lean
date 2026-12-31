module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.CutsGap

public section

namespace OAI.NumberTheory.Langlands.RankPP

variable {C : Ac} (S : RankPP C) {X Y : C}

theorem gap_map (f : Mor X Y) (p q) :
    gap (S.map f p) (S.map f q) ≤ gap p q := S.mono.gap_map f p q

theorem dist_map (f : Mor X Y) (p q) :
    dist (S.map f p) (S.map f q) ≤ dist p q := by
  rw [S.dist_eq, S.dist_eq]
  exact S.mono.dist_map f p q

theorem lipschitz_map (f : Mor X Y) : LipschitzWith 1 (S.map f) :=
  LipschitzWith.of_dist_le_mul fun p q => by simpa using S.dist_map f p q

theorem continuous_map (f : Mor X Y) : Continuous (S.map f) :=
  (S.lipschitz_map f).continuous

theorem gap_pre (f : Mor X Y) (p q) :
    gap (S.pre f p) (S.pre f q) ≤ gap p q := S.mono.gap_pre f p q

theorem dist_pre (f : Mor X Y) (p q) :
    dist (S.pre f p) (S.pre f q) ≤ dist p q := by
  rw [S.dist_eq, S.dist_eq]
  exact S.mono.dist_pre f p q

theorem lipschitz_pre (f : Mor X Y) : LipschitzWith 1 (S.pre f) :=
  LipschitzWith.of_dist_le_mul fun p q => by simpa using S.dist_pre f p q

theorem continuous_pre (f : Mor X Y) : Continuous (S.pre f) :=
  (S.lipschitz_pre f).continuous

end OAI.NumberTheory.Langlands.RankPP
