module

public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorOp

/-! Opposites respect scaling and tensor measurement. Does not choose an Abel model on the opposite. -/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

variable {C : Ac} {D : Ac}

theorem AF.scales_op_iff [Abel C] [Abel C.op] [Measured C]
    [Abel D] [Abel D.op] [Measured D] {F : AF C D} {r : ℝ} :
    F.op.Scales r ↔ F.Scales r := by
  constructor
  · exact fun h => ⟨(F.exact_op).mp h.exact, fun X => h.len_mul X.op, h.nonneg⟩
  · exact fun h => ⟨(F.exact_op).mpr h.exact, fun X => h.len_mul X.unop, h.nonneg⟩

variable [Tensor C]

instance TensorMeasured.op [Abel C] [Abel C.op] [Measured C] [TensorMeasured C] :
    TensorMeasured C.op where
  tLeft_exact X := (AF.exact_op _).mpr (tLeft_exact X.unop)
  tRight_exact X := (AF.exact_op _).mpr (tRight_exact X.unop)
  len_tObj X Y := TensorMeasured.len_tObj X.unop Y.unop
  len_tUnit' := TensorMeasured.len_tUnit' (C := C)

end OAI.NumberTheory.Langlands
