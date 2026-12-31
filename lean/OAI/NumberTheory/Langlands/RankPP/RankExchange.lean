module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! The exchange identity and iso invariance in terms of rank. -/

public section

namespace OAI.NumberTheory.Langlands.RankPP

variable {C : Ac} {X Y : C} (S : RankPP C)

theorem rk_exchange (f : Mor X Y) (p : S.pred X) (q : S.pred Y) :
    rk (p ⊓ S.pre f q) + rk (S.map f p ⊔ q) = rk p + rk q :=
  S.len.exchange f p q

theorem rk_map_iso (e : IsoA X Y) (p : S.pred X) :
    rk (S.map e.hom p) = rk p := by
  have h := S.len.add e.hom p
  rw [S.pre_hom_bot, inf_bot_eq, S.len.bot, zero_add] at h
  exact h.symm

end OAI.NumberTheory.Langlands.RankPP
