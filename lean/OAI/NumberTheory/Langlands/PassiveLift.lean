module

public import OAI.NumberTheory.Langlands.EN.LiftGeo
public import OAI.NumberTheory.Langlands.EN.Screen

/-!
# From a system lift to a passive screen
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac.{0}} [Tensor C] [Rows C]

/-- A row of a system as a bundled probability-units BT space. -/
@[implicit_reducible]
def LMS.prob (S : LMS C) (A : Row C) : BTProb where
  carrier := S A
  mass := S.mass A
  rk_zero := S.rk_zero A
  rankCC := BTMetric.rankCC _

namespace EN.LiftGeo

variable {S : LMS C} {K : LabelKit} {G : Geo K} {F : SGFun K.groupoid (Row.core C)}
  (L : LiftGeo G S F) (A : Lab K)

def screen : Screen G A (S.prob (F.row A)) where
  view := L.map
  zero := L.map_zero A
  hasResidual := L.hasResidual A

def keys : (L.screen A).Keys where
  act e := S.act (F.iso e)
  refl x := by
    have h : F.iso (Lab.Gate.refl A) = .refl _ := F.iso_id A
    rw [h, S.act_refl]
  trans e f x := by
    have h : F.iso (e.trans f) = (F.iso e).trans (F.iso f) := F.iso_seq e f
    rw [h, S.act_trans]
  view := L.map_push
  zero e := S.act_zero _
  mono e := S.act_mono _
  map_shift e := S.act_shift _
  map_rk e := S.rk_act _

class SolidAPI : Prop where
  solid {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {K : LabelKit} {G : Geo K}
    {F : SGFun K.groupoid (Row.core C)} (L : LiftGeo G S F) (A : Lab K) : (L.screen A).Solid

export SolidAPI (solid)

end EN.LiftGeo

end OAI.NumberTheory.Langlands
