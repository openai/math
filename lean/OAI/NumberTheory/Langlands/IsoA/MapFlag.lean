module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Transporting scores along an isomorphism

`IsoA.score` transports every level by `IsoA.sub`. For laws and algebraic
operations, unfold `IsoA.score` to use the `RankHom.mapScore` API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IsoA

variable {C : Ac} [Abel C] [Measured C] {X Y Z : C}
  (e : IsoA X Y)

@[simp] theorem rk_sub (V : Sb X) : rk (e.sub V) = rk V :=
  (len C).sb_push_monic e.hom_monic V

def rankHom : RankHom (Sb X) (Sb Y) where
  toFun := e.sub
  map_sup' := map_sup e.sub
  map_inf' := map_inf e.sub
  map_top' := map_top e.sub
  map_bot' := map_bot e.sub
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' V := (e.rk_sub V).trans (one_mul _).symm

@[simp] theorem scale_rankHom : e.rankHom.scale = 1 := rfl

theorem rankHom_apply (V : Sb X) : e.rankHom V = e.sub V := rfl

variable [LengthComplete C] (F : Score (Sb X))

def score : Score (Sb Y) := e.rankHom.mapScore F

@[simp] theorem ge_score (t : ℝ) : (e.score F).ge t = e.sub (F.ge t) := rfl

@[simp] theorem gt_score (t : ℝ) : (e.score F).gt t = e.sub (F.gt t) :=
  e.rankHom.gt_mapScore F t

@[simp] theorem refl_score : (refl X).score F = F :=
  Score.ext (funext fun _ => Mor.aid_push _)

theorem trans_score (d : IsoA Y Z) : (e.trans d).score F = d.score (e.score F) :=
  Score.ext (funext fun _ => e.trans_sub d _)

@[simp] theorem symm_score_score : e.symm.score (e.score F) = F := by
  rw [← trans_score]; simp

@[simp] theorem score_symm_score (G : Score (Sb Y)) : e.score (e.symm.score G) = G :=
  e.symm.symm_score_score G

end OAI.NumberTheory.Langlands.IsoA
