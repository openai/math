module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.TensorOp

/-!
# Opposite row structure

Double opposite is definitional.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]

instance Rows.op : Rows C.op where
  Grade := Rows.Grade C
  Active g X := Rows.Active g X.unop
  dim g X := Rows.dim g X.unop
  active_one := Rows.active_one
  active_mul := Rows.active_mul
  active_sum := Rows.active_sum
  dim_pos := Rows.dim_pos
  dim_one := Rows.dim_one
  dim_mul := Rows.dim_mul
  dim_sum := Rows.dim_sum
  dim_iso h k e := Rows.dim_iso h k e.unop.symm

namespace Row

def op (A : Row C) : Row C.op := ⟨A.obj.op, A.grade, A.active⟩

def unop (A : Row C.op) : Row C := ⟨A.obj.unop, A.grade, A.active⟩

@[simp] theorem unop_op (A : Row C) : A.op.unop = A := rfl
@[simp] theorem op_unop (A : Row C.op) : A.unop.op = A := rfl

theorem Same.op {A B : Row C} (h : A.Same B) : A.op.Same B.op := h
theorem Same.unop {A B : Row C.op} (h : A.Same B) : A.unop.Same B.unop := h

def Iso.opFlip {A B : Row C} (e : A.Iso B) : A.op.Iso B.op :=
  ⟨e.toIsoA.op.symm, e.same.op⟩

def Iso.unopFlip {A B : Row C.op} (e : A.Iso B) : A.unop.Iso B.unop :=
  ⟨e.toIsoA.unop.symm, e.same.unop⟩

end Row
end OAI.NumberTheory.Langlands
