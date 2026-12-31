module

public import OAI.NumberTheory.Langlands.LMSRegular
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import Mathlib.Algebra.Group.PUnit

/-!
# From pure to mixed rows

Used to apply arithmetic realization in a setting with graded rows
(P1 Q, P1 separation existence).

* `Rows.Mixable C` is the hypothesis: unlike grades orthogonal; rows span
  under direct sums.
* The mixed system `Mixed C` has the same underlying category,
  with a regular row system. Parameter: `[Rows.MixedData C]`
  (the dimension on all objects). Existence under Mixable: see `LMS.HullAPI`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

/-- Mixed rows on the same category. Wrapper to distinguish the Rows instances. -/
def Mixed (C : Ac) : Ac := C

instance {C : Ac} [h : Tensor C] : Tensor (Mixed C) := h
instance {C : Ac} [h : QLinear C] : QLinear (Mixed C) := h

namespace Rows

/-- Closure of rows by direct sums and isomorphism. -/
inductive Spans {C : Ac} [Tensor C] [Rows C] : C → Prop
  | zero {X} : IsZeroA X → Spans X
  | row (A : Row C) : Spans A.obj
  | bip {X Y} : Spans X → Spans Y → Spans (bip X Y)
  | iso {X Y} : Spans X → IsoA X Y → Spans Y

class Mixable (C : Ac) [Tensor C] [Rows C] : Prop where
  orthog {A B : Row C} : ¬ A.Same B → ∀ f : Mor A.obj B.obj, f = 0
  span (X : C) : Spans X

class MixedData (C : Ac) [Tensor C] [Rows C] extends Mixable C where
  size : C → ℝ
  size_row (A : Row C) : size A.obj = A.dim
  size_pos {X} : 0 < size X ↔ ¬ IsZeroA X
  size_mul (X Y) : size (X ⊗ₒ Y) = size X * size Y
  size_bip (X Y) : size (bip X Y) = size X + size Y
  size_iso {X Y} : IsoA X Y → size X = size Y

end Rows

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]

open Rows.MixedData

instance : Rows (Mixed C) where
  Grade := PUnit
  Active _ X := 0 < size (C := C) X
  active_one := (1 : Row C).dim_pos.trans_eq (size_row (1 : Row C)).symm
  active_mul {_ _ X Y} h k := (mul_pos h k).trans_eq (size_mul (C := C) X Y).symm
  active_sum {_ X Y} h k := (add_pos h k).trans_eq (size_bip (C := C) X Y).symm
  dim _ X := size (C := C) X
  dim_pos h := h
  dim_one := (size_row (1 : Row C)).trans Row.dim_one
  dim_mul _ _ := size_mul (C := C) _ _
  dim_sum _ _ := size_bip (C := C) _ _
  dim_iso _ _ := size_iso (C := C)

instance : Rows.Regular (Mixed C) where
  subsingleton := inferInstanceAs (Subsingleton PUnit)
  active h := (size_pos (C := C)).mpr h

namespace Row

@[instance_reducible] def mix (A : Row C) : Row (Mixed C) :=
  ⟨A.obj, 1, A.dim_pos.trans_eq (size_row A).symm⟩

def Iso.mix {A B : Row C} (e : A.Iso B) : A.mix.Iso B.mix :=
  ⟨e.toIsoA, Row.same _ _⟩

@[simp] theorem dim_mix (A : Row C) : A.mix.dim = A.dim := size_row A

theorem mix_one : (1 : Row C).mix = 1 := rfl
theorem mix_sum {A B : Row C} (h : A.Same B) : h.sum.mix = A.mix + B.mix := rfl
theorem mix_mul (A B : Row C) : (A * B).mix = A.mix * B.mix := rfl

def mixSupport (A : Row (Mixed C)) : Set (Rows.Grade C) :=
  {g | ∃ B : Row C, B.grade = g ∧ ∃ f : Mor B.mix.obj A.obj, f ≠ 0}

def Sep (A B : Row (Mixed C)) : Prop := Disjoint A.mixSupport B.mixSupport

end Row
end OAI.NumberTheory.Langlands
