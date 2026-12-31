module

public import OAI.NumberTheory.Langlands.AcOp
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Tensor product on the opposite category. Twice opposite is definitionally original. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac}

instance SemTensor.op [SemTensor C] : SemTensor C.op where
  tObj X Y := (X.unop ⊗ₒ Y.unop).op
  tMap f g := (f.unop ⊗ₐ g.unop).op
  tMap_aid X Y := SemTensor.tMap_aid X.unop Y.unop
  tMap_seq f f' g g' := SemTensor.tMap_seq f'.unop f.unop g'.unop g.unop
  add_tMap f f' g := SemTensor.add_tMap f.unop f'.unop g.unop
  tMap_add f g g' := SemTensor.tMap_add f.unop g.unop g'.unop
  tAssoc X Y Z := (SemTensor.tAssoc X.unop Y.unop Z.unop).symm.op
  tAssoc_nat f g h := (tAssoc_inv_nat f.unop g.unop h.unop).symm
  tPentagon W X Y Z :=
    congrArg IsoA.inv (tPentagon_iso W.unop X.unop Y.unop Z.unop)
  tBraid X Y := (SemTensor.tBraid X.unop Y.unop).symm.op
  tBraid_nat f g := (tBraid_inv_nat f.unop g.unop).symm
  tSymmetry X Y := congrArg IsoA.inv (tSymmetry_iso X.unop Y.unop)
  tHexagon X Y Z := congrArg IsoA.inv (tHexagon_iso X.unop Y.unop Z.unop)

instance Tensor.op [Tensor C] : Tensor C.op where
  tUnit := (Langlands.tUnit C).op
  tLUnit X := (Tensor.tLUnit X.unop).symm.op
  tRUnit X := (Tensor.tRUnit X.unop).symm.op
  tLUnit_nat f := (tLUnit_inv_nat f.unop).symm
  tRUnit_nat f := (tRUnit_inv_nat f.unop).symm
  tTriangle X Y := congrArg IsoA.inv (tTriangle_iso X.unop Y.unop)

def STFun.op [SemTensor C] [SemTensor D] (F : STFun C D) : STFun C.op D.op where
  toAF := F.toAF.op
  mul X Y := (F.mul X.unop Y.unop).symm.op
  mul_nat f g := (F.mul_inv_nat f.unop g.unop).symm
  assoc X Y Z := congrArg IsoA.inv (F.assoc_iso X.unop Y.unop Z.unop)
  braid X Y := congrArg IsoA.inv (F.braid_iso X.unop Y.unop)

def TFun.op [Tensor C] [Tensor D] (F : TFun C D) : TFun C.op D.op where
  toSTFun := F.toSTFun.op
  unit := F.unit.symm.op
  lunit X := congrArg IsoA.inv (F.lunit_iso X.unop)
  runit X := congrArg IsoA.inv (F.runit_iso X.unop)

def STFun.unop [SemTensor C] [SemTensor D] (F : STFun C.op D.op) : STFun C D := F.op
def TFun.unop [Tensor C] [Tensor D] (F : TFun C.op D.op) : TFun C D := F.op

end OAI.NumberTheory.Langlands
