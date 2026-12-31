module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RankPP.RankIso

/-!
# Transporting ranks by isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP

open scoped Ac

variable {C : Ac} (S : RankPP C) {X Y : C}

theorem rk_map_hom (e : IsoA X Y) (p : S.pred X) : rk (S.map e.hom p) = rk p :=
  ((S.rankIso e).rk_apply p).trans (one_mul _)

theorem gap_map_hom (e : IsoA X Y) (p q : S.pred X) :
    gap (S.map e.hom p) (S.map e.hom q) = gap p q :=
  ((S.rankIso e).gap_apply p q).trans (one_mul _)

theorem dist_map_hom (e : IsoA X Y) (p q : S.pred X) :
    dist (S.map e.hom p) (S.map e.hom q) = dist p q :=
  ((S.rankIso e).rdist_apply p q).trans (one_mul _)

theorem rk_map_eq_sub (f : Mor X Y) (p : S.pred X) :
    rk (S.map f p) = rk p - rk (p ⊓ S.pre f ⊥) := by
  rw [S.rk_eq, S.rk_eq, S.rk_eq, S.len.add f p, add_sub_cancel_left]

end OAI.NumberTheory.Langlands.RankPP
