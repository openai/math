module

public import OAI.NumberTheory.Langlands.TensorScalar
public import OAI.NumberTheory.Langlands.AbelEnd

/-! # The commutative ring of scalars -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
variable {C D : Ac} [Tensor C] [Tensor D]

instance : CommRing (Mor (tUnit C) (tUnit C)) where
  mul_comm _ _ := tUnit_end_comm _ _

/-- Scalar homomorphism at X. -/
def tScalarHom (X : C) : Mor (tUnit C) (tUnit C) →+* Mor X X where
  toFun a := tScalar a X
  map_zero' := tScalar_zero X
  map_one' := tScalar_aid X
  map_add' _ _ := tScalar_add ..
  map_mul' _ _ := tScalar_seq ..

@[simp] theorem tScalarHom_apply (X : C) (a) : tScalarHom X a = tScalar a X := rfl

def TFun.mapUnitHom (F : TFun C D) : Mor (tUnit C) (tUnit C) →+* Mor (tUnit D) (tUnit D) where
  toFun a := F.mapUnit a
  map_zero' := F.mapUnit_zero
  map_one' := F.mapUnit_aid
  map_add' := F.mapUnit_add
  map_mul' _ _ := F.mapUnit_seq ..

@[simp] theorem TFun.mapUnitHom_apply (F : TFun C D) (a) : F.mapUnitHom a = F.mapUnit a := rfl

end OAI.NumberTheory.Langlands
