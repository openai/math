module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Latch
public import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Identifying horizontal cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Tensor C] [Tensor D]
  {F : TFun K C} {G : TFun K D} {X Y Z : K}

namespace Latch

variable (l : Latch F G) [Abel C] [Measured C] [TensorMeasured C]

abbrev ink := l.left.wireSys

theorem cyl (p : F.wireSys.pred X) (Y : K) :
    F.wireSys.ten.cyl Y p = (l.ink.pull l.inc).ten.cyl Y p := by
  rw [WireSys.pull_cyl]
  exact (l.ink.map_aid (l.ink.ten.cyl (l.inc Y) (X := l.inc X) p)).symm

def enter : F.wireSys.Emb (l.ink.pull l.inc) where
  toHom := (WireSys.Emb.id F.wireSys).toHom
  app_cyl Y {_} p := l.cyl p Y
  rk_app _ := rfl

def exit : (l.ink.pull l.inc).Emb F.wireSys where
  toHom := (WireSys.Emb.id F.wireSys).toHom
  app_cyl Y {_} p := (l.cyl p Y).symm
  rk_app _ := rfl

end Latch

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
