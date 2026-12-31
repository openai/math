module

public import OAI.NumberTheory.Langlands.LabelUltra
public import OAI.NumberTheory.Langlands.KitFun.Functor

/-!
# Removing size restrictions on ultraproduct kits
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LabelFamily

open Lab

noncomputable section

variable {I : Type} (F : LabelFamily I)

/-- The family with size restrictions removed. -/
abbrev oversized : LabelFamily I where
  U := F.U
  K := F.K
  ok _ := True
  ok_unit := trivial
  ok_prod _ _ := trivial

/-- Inclusion into oversized kit. -/
abbrev enlarge : KitFun F.kit F.oversized.kit where
  obj A := ⟨A, A.seq, trivial, A.cls, A.surjective_cls, A.cls_eq_iff⟩
  map f := ⟨f, f.isMap⟩
  pairMap _ _ := .id _
  Coord := Unit
  read _ x := x
  read_map _ _ _ := rfl
  read_pairMap _ _ := rfl
  read_ext h := h ()

theorem enlarge_mul (A B) : F.enlarge.mul A B = Gate.refl _ := rfl

end

end OAI.NumberTheory.Langlands.LabelFamily
