module

public import OAI.NumberTheory.Langlands.WireSys.FromFlat
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.Obs.OnArrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted

/-!
# A relay of observations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C : Ac.{0}} [Tensor K] [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {F : TFun K C} {A : Armor} {G : TFun K A.B.N}

/-- Transfer from horizontal to the views of an armor. -/
structure Relay (F : TFun K C) (A : Armor) (G : TFun K A.B.N) where
  view (v : A.View) : F.wireSys.Spec ((A.port v).pull G).sys
  home {X} (p : F.wireSys.pred X) : F.wireSys.FromFlat p
  flat (v : A.View) {X} (p : F.wireSys.pred X) :
    ((A.port v).pull G).sys.FromFlat ((view v).sp p)
  graph {X Y : K} (p : F.wireSys.pred (bip X Y))
    (f : ∀ v, Mor ((A.eye v).eval (G X)) ((A.eye v).eval (G Y))) :
    (∀ v, (view v).sp p =
      ((A.port v).pull G).tag ((G.toAF.seq (A.eye v).eval).graphSb (f v))) →
    ∃ g, ∀ v, (A.eye v).eval.map g = f v

namespace Relay

def obs (r : Relay F A G) (v : A.View) :
    Obs F.toAF.rankPP (G.toAF.seq (A.eye v).eval).rankPP where
  toSpMap := (r.view v).toSpMap
  scale := 1
  nonneg := zero_le_one
  len {X} p := by
    rw [one_mul]
    let z : Sb ((A.eye v).eval (G X)) := (r.view v).sp p
    have h := (r.view v).rk_sp p
    change (len _).sb z / (A.port v).W = _ at h
    rw [A.w v, div_one] at h
    exact h

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
