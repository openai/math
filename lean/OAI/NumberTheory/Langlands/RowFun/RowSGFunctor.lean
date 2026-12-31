module

public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.RowFun.RowFun

/-! # Row functor on cores -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RowFun
variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D]
  (F : RowFun C D)

def asSGFun : SGFun (Row.core C) (Row.core D) where
  obj := F.row
  map f := F.rowIso f
  map_id x := F.rowIso_refl x
  map_seq f g := F.rowIso_trans f g
  mul := F.mulIso
  unit := F.unitIso
  mul_nat _ _ := Row.Iso.ext (F.mul_nat ..)
  assoc _ _ _ := Row.Iso.ext (F.assoc ..)
  braid _ _ := Row.Iso.ext (F.braid ..)
  lunit _ := Row.Iso.ext (F.lunit ..)
  runit _ := Row.Iso.ext (F.runit ..)

end OAI.NumberTheory.Langlands.RowFun
