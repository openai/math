module

public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Spooling measured categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {K : Ac} [Tensor K]

@[instance_reducible]
def SpoolData.length (K : Ac) [Abel K] [Tensor K] [Measured K] [TensorMeasured K] :
    SpoolData K where
  mass := len K
  nonneg := (len K).nonneg
  zero := (len K).zero
  add := by exact (len K).bip
  one := len_tUnit K
  mul := TensorMeasured.len_tObj

@[instance_reducible]
def SpoolData.op (S : SpoolData K) : SpoolData K.op where
  mass := S.mass
  nonneg := S.nonneg
  zero := S.zero
  add := S.add
  one := S.one
  mul := S.mul

namespace UFrame

open CategoryTheory.Langlands

variable {I : Type*} (U : UFrame I) (S : SpoolData K)

/-- Diagonal inclusion, strict on tensor structural maps. -/
@[instance_reducible]
def spoolDiagonal : TFun K (U.spool (fun _ => S)) where
  obj X := ⟨fun _ => X, S.mass X, Filter.Eventually.of_forall (fun _ => le_rfl)⟩
  map f := U.spoolMor (fun _ => S) _ _ (fun _ => f)
  map_add _ _ := rfl
  map_aid _ := rfl
  map_seq _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

end UFrame

end OAI.NumberTheory.Langlands
