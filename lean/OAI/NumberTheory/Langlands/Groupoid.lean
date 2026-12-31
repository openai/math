module

public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.SG

/-!
# Symmetric monoidal groupoid of labels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Lab

/-- Labels as registers and gates as arrows. -/
@[instance_reducible]
def LabelKit.groupoid (K : LabelKit) : SG where
  Carrier := Lab K
  Hom := Gate
  id := Gate.refl
  seq := Gate.trans
  inv := Gate.symm
  id_seq _ := rfl
  seq_id _ := rfl
  seq_assoc _ _ _ := rfl
  seq_inv e := Gate.ext (fun x => e.symm_apply_apply x)
  inv_seq e := Gate.ext (fun x => e.apply_symm_apply x)
  unit := K.unit
  mul := Lab.prod
  tensor := Gate.prod
  tensor_id _ _ := rfl
  tensor_seq _ _ _ _ := rfl
  assoc := Gate.assoc
  braid := Gate.swap
  lUnit := Gate.unitProd
  rUnit := Gate.prodUnit
  assoc_nat _ _ _ := rfl
  braid_nat _ _ := rfl
  lUnit_nat _ := rfl
  rUnit_nat _ := rfl
  pentagon _ _ _ _ := rfl
  symmetry _ _ := rfl
  hexagon _ _ _ := rfl
  triangle _ _ := rfl

/-- Restrict a repetition functor to gates. -/
@[instance_reducible]
noncomputable def KitFun.sg {K L : LabelKit} (F : KitFun K L) :
    SGFun K.groupoid L.groupoid where
  obj := F
  map := F.gate
  map_id := F.gate_refl
  map_seq := F.gate_trans
  mul := F.mul
  unit := F.unit
  mul_nat := F.mul_nat
  assoc := F.assoc
  braid := F.swap
  lunit := F.unitProd
  runit := F.prodUnit

end OAI.NumberTheory.Langlands
