module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Isomorphisms as rank-preserving homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP

variable {C : Ac} (S : RankPP C) {X Y : C}

/-- Transport by an isomorphism. -/
def rankIso (e : IsoA X Y) : RankHom (S.pred X) (S.pred Y) where
  toFun := S.map e.hom
  map_sup' := by exact S.map_sup _
  map_inf' := by exact map_inf (S.iso e)
  map_top' := by exact S.map_hom_top e
  map_bot' := by exact S.map_bot _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := by
    have h := S.len.add e.hom p
    rw [S.pre_hom_bot, inf_bot_eq, S.len.bot, zero_add] at h
    rw [one_mul]
    exact h.symm

@[simp] theorem rankIso_apply (e : IsoA X Y) (p : S.pred X) :
    S.rankIso e p = S.map e.hom p := rfl

@[simp] theorem rankIso_scale (e : IsoA X Y) : (S.rankIso e).scale = 1 := rfl

end OAI.NumberTheory.Langlands.RankPP
