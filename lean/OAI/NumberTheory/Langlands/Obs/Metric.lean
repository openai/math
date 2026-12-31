module

public import OAI.NumberTheory.Langlands.ObsBasic
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import Mathlib.Topology.MetricSpace.Lipschitz

public section

namespace OAI.NumberTheory.Langlands.Obs

variable {C : Ac} {S T : RankPP C ℝ} (o : Obs S T) {X : C}

theorem rk_sp (p : S.pred X) : rk (o.sp p) = o.scale * rk p := o.len p

theorem gap_sp_le (p q : S.pred X) :
    gap (o.sp p) (o.sp q) ≤ o.scale * gap p q := o.gap_le p q

theorem dist_sp_le (p q : S.pred X) :
    dist (o.sp p) (o.sp q) ≤ o.scale * dist p q := by
  rw [S.dist_eq, T.dist_eq]
  exact o.dist_le p q

theorem lipschitz : LipschitzWith ⟨o.scale, o.nonneg⟩ (o.sp (X := X)) :=
  LipschitzWith.of_dist_le_mul (o.dist_sp_le · ·)

theorem continuous : Continuous (o.sp (X := X)) := o.lipschitz.continuous

end OAI.NumberTheory.Langlands.Obs
