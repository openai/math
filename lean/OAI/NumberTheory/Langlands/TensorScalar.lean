module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Scalar action of tensor-unit endomorphisms

We give elementary proofs using naturality. In particular they don't need
to invoke coherence results. For example the action at X can be computed
by conjugating along the left unitor but then, being central by naturality,
it could also be computed with any other isomorphism of this shape.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]

/-- The scalar action induced by a unit endomorphism. -/
def tScalar (a : Mor (tUnit C) (tUnit C)) (X : C) : Mor X X :=
  (tLUnit X).inv ≫ₐ a ▷ₐ X ≫ₐ (tLUnit X).hom

@[simp] theorem tScalar_aid (X : C) :
    tScalar (aid (tUnit C)) X = aid X := by simp [tScalar]

variable (a b : Mor (tUnit C) (tUnit C)) {X Y : C}

@[simp] theorem tScalar_add (X : C) : tScalar (a + b) X = tScalar a X + tScalar b X := by
  unfold tScalar
  rw [add_tMap, Mor.add_seq, Mor.seq_add]

@[simp] theorem tScalar_zero (X : C) : tScalar 0 X = 0 :=
  add_left_cancel (by rw [← tScalar_add, zero_add, add_zero] :
    tScalar 0 X + tScalar 0 X = tScalar 0 X + 0)

@[simp] theorem tScalar_seq (X : C) :
    tScalar (a ≫ₐ b) X = tScalar a X ≫ₐ tScalar b X := by
  simp [tScalar, wr_seq]

private theorem unitor_tScalar (X : C) :
    (tLUnit X).hom ≫ₐ tScalar a X = a ▷ₐ X ≫ₐ (tLUnit X).hom := by
  simp [tScalar]

theorem tScalar_nat (f : Mor X Y) :
    tScalar a X ≫ₐ f = f ≫ₐ tScalar a Y := by
  apply (tLUnit X).hom_isIso.cancel_left.mp
  rw [raₐ% unitor_tScalar, ← tLUnit_nat, ← raₐ% tLUnit_nat, unitor_tScalar,
    raₐ% wr_seq_wl, raₐ% wl_seq_wr]

theorem tScalar_slide (f : Mor (tUnit C ⊗ₒ X) Y) :
    f ≫ₐ tScalar a Y = a ▷ₐ X ≫ₐ f := by
  have h := Mor.pre (tLUnit X).hom (tScalar_nat a ((tLUnit X).inv ≫ₐ f)).symm
  rw [Mor.seq_assoc _ f, IsoA.hom_inv_seq, raₐ% unitor_tScalar, IsoA.hom_inv_seq] at h
  exact h

@[simp] theorem tScalar_unit :
    tScalar a (tUnit C) = a := by
  apply (tRUnit (tUnit C)).hom_isIso.cancel_left.mp
  rw [tScalar_slide, tRUnit_nat]

theorem tUnit_end_comm :
    a ≫ₐ b = b ≫ₐ a := by
  simpa only [tScalar_unit] using tScalar_nat a b

theorem tScalar_tensor_left (X Y : C) :
    tScalar a (X ⊗ₒ Y) = tScalar a X ▷ₐ Y := by
  have aux : ((tLUnit X).hom ▷ₐ Y).IsIso :=
    (tRight Y).map_isIso (tLUnit X).hom_isIso
  apply aux.cancel_left.mp
  have h := Mor.pre (tAssoc _ _ _).hom
    (tScalar_slide a ((tAssoc (tUnit C) X Y).inv ≫ₐ (tLUnit X).hom ▷ₐ Y))
  rw [Mor.seq_assoc (tAssoc _ _ _).inv, IsoA.hom_inv_seq] at h
  rw [h, ← wr_seq, unitor_tScalar, wr_seq]
  rw [← tMap_aid, ← raₐ% tAssoc_nat, IsoA.hom_inv_seq]

theorem tScalar_tensor_right (X Y : C) :
    tScalar a (X ⊗ₒ Y) = X ◁ₐ tScalar a Y := by
  apply (tBraid X Y).hom_isIso.cancel_right.mp
  rw [tScalar_nat, tScalar_tensor_left, tBraid_nat]

theorem tScalar_slide_right (f : Mor (X ⊗ₒ tUnit C) Y) :
    f ≫ₐ tScalar a Y = X ◁ₐ a ≫ₐ f := by
  rw [← tScalar_nat, tScalar_tensor_right, tScalar_unit]

namespace TFun

/-- Action on scalars. -/
def mapUnit (F : TFun C D) (a : Mor (tUnit C) (tUnit C)) : Mor (tUnit D) (tUnit D) :=
  F.unit.hom ≫ₐ F.map a ≫ₐ F.unit.inv

@[simp] theorem mapUnit_aid (F : TFun C D) : F.mapUnit (aid _) = aid _ := by simp [mapUnit]

@[simp] theorem mapUnit_zero (F : TFun C D) : F.mapUnit 0 = 0 := by simp [mapUnit]

@[simp] theorem mapUnit_add (F : TFun C D) (a b : Mor (tUnit C) (tUnit C)) :
    F.mapUnit (a + b) = F.mapUnit a + F.mapUnit b := by
  simp [mapUnit, Mor.add_seq, Mor.seq_add]

@[simp] theorem mapUnit_seq (F : TFun C D) (a b : Mor (tUnit C) (tUnit C)) :
    F.mapUnit (a ≫ₐ b) = F.mapUnit a ≫ₐ F.mapUnit b := by simp [mapUnit]

theorem mapUnit_unit (F : TFun C D) (a : Mor (tUnit C) (tUnit C)) :
    F.mapUnit a ≫ₐ F.unit.hom = F.unit.hom ≫ₐ F.map a := by simp [mapUnit]

theorem map_tScalar (F : TFun C D) (a : Mor (tUnit C) (tUnit C)) (X : C) :
    F.map (tScalar a X) = tScalar (F.mapUnit a) (F X) := by
  apply (tLUnit (F X)).hom_isIso.cancel_left.mp
  rw [unitor_tScalar, ← F.lunit, Mor.seq_assoc, Mor.seq_assoc,
    ← AF.map_seq, unitor_tScalar, AF.map_seq,
    ← raₐ% STFun.mul_nat, AF.map_aid, ← raₐ% wr_seq, ← raₐ% wr_seq, mapUnit_unit]

end TFun

end OAI.NumberTheory.Langlands
