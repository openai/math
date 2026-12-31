module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.WT
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Toll
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.SpMap.Regular
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Displaying horizontal ink
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

/-- An observation family preserving rank and incidence. -/
structure Display (T : WireSys N) (A : Armor) where
  via : TFun N A.B.N
  look (v : A.View) : SpMap T.toRawPP ((A.port v).pull via).sys.toRawPP
  size (v : A.View) {X} (p : T.pred X) : rk ((look v).sp p) = rk p

namespace Display

variable {A : Armor} (d : Display T A) (v : A.View)

abbrev eye := d.via.toAF.seq (A.eye v).eval

abbrev cut (p : T.pred X) : Sb (d.eye v X) := (d.look v).sp p

theorem kernel {f : Mor X Y} {g : Mor Y X} (h : f ≫ₐ g ≫ₐ f = f) :
    ((d.eye v).map f).ker = d.cut v (T.pre f ⊥) :=
  ((d.eye v).map f).pull_bot.symm.trans ((d.look v).sp_pre_bot_regular h).symm

theorem rank (X : N) : (A.eye v).toll.rank (d.via X) = T.mass X := by
  have h := d.size v (⊤ : T.pred X)
  rw [(d.look v).sp_top] at h
  exact (A.rank v _).symm.trans (((A.port v).mass_eq _).symm.trans h)

theorem cost (f : Mor X Y) :
    (A.eye v).toll.cost (d.via.map f) ≤ (weight T).cost f := by
  let P := (A.port v).pull d.via
  let z := (d.eye v).map f
  have h : P.sys.map f ((d.look v).sp ⊤) ≤ (d.look v).sp (T.map f ⊤) :=
    (d.look v).inc f le_rfl
  rw [(d.look v).sp_top] at h
  change P.tag (z.push ⊤) ≤ _ at h
  rw [z.push_top] at h
  have i := rk_mono h
  rw [d.size, P.rk_tag] at i
  rw [(A.eye v).toll_cost, ← (A.socket v).fit.w]
  exact i

end Display

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
