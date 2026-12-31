module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.AcBasic

/-! Ungraded systems. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]

theorem Row.not_isZero (A : Row C) : ¬ IsZeroA A.obj := by
  intro h
  let B := (Row.Same.refl A).sum
  have h' : IsZeroA (bip A.obj A.obj) := by
    unfold IsZeroA
    apply bip.ext_out <;> exact (h.eq_from _).trans (h.eq_from _).symm
  let e : A.Iso B := ⟨h.iso h', by simp [B, Same]⟩
  exact (lt_add_of_pos_right A.dim A.dim_pos).ne (e.dim_eq.trans (dim_sum _))

/-- Ungraded case: unique grade and all nonzero objects active. -/
class Rows.Regular (C : Ac) [Tensor C] [Rows C] : Prop where
  subsingleton : Subsingleton (Rows.Grade C)
  active {X : C} : ¬ IsZeroA X → Rows.Active 1 X

attribute [instance] Rows.Regular.subsingleton

variable [Rows.Regular C]

theorem Row.same (A B : Row C) : A.Same B := Subsingleton.elim A.grade B.grade

def Row.of {X : C} (h : ¬ IsZeroA X) : Row C :=
  ⟨X, 1, Rows.Regular.active h⟩

namespace Row

theorem obj_injective : Function.Injective (Row.obj (C := C)) :=
  fun _ _ h => Row.ext h (Subsingleton.elim ..)

@[simp] theorem of_obj (A : Row C) : of A.not_isZero = A := obj_injective rfl

instance : Add (Row C) := ⟨fun A B => (same A B).sum⟩

@[simp] theorem dim_add (A B : Row C) : (A + B).dim = A.dim + B.dim :=
  dim_sum _

end Row
end OAI.NumberTheory.Langlands
