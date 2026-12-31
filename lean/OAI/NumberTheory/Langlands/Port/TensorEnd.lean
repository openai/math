module

public import OAI.NumberTheory.Langlands.TensorPortBasic
public import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Endomorphism action of ports -/

public section

namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

variable {C : Ac} [Tensor C] {X Y Z : C}

private def insertRep (P : C) (e : IsoA (X ⊗ₒ P) Y) : Mor X X →+* Mor Y Y where
  toFun f := e.inv ≫ₐ f ▷ₐ P ≫ₐ e.hom
  map_zero' := by
    have h : (0 : Mor X X) ▷ₐ P = 0 := (tRight P).map_zero _ _
    rw [h, Mor.zero_seq, Mor.seq_zero]
  map_one' := by simp [Mor.one_def]
  map_add' _ _ := by rw [add_tMap, Mor.add_seq, Mor.seq_add]
  map_mul' _ _ := by
    simp only [Mor.mul_def, wr_seq, Mor.seq_assoc]
    rw [← Mor.seq_assoc e.hom, e.hom_inv, Mor.aid_seq]

private theorem hom_insertRep (P : C) (e : IsoA (X ⊗ₒ P) Y) (f : Mor X X) :
    e.hom ≫ₐ insertRep P e f = f ▷ₐ P ≫ₐ e.hom :=
  e.hom_seq_eq_iff.mpr rfl

/-- Insert an endomorphism along a tensor port. -/
def insert (p : Port X Y) : Mor X X →+* Mor Y Y :=
  Port.lift insertRep (by
    intro P a Q b e h
    apply RingHom.ext
    intro f
    apply a.hom_isIso.cancel_left.mp
    rw [hom_insertRep, ← h, Mor.seq_assoc, hom_insertRep,
      ← Mor.seq_assoc, wr_seq_wl, ← Mor.seq_assoc, wl_seq_wr]) p

theorem insert_mk (P : C) (e : IsoA (X ⊗ₒ P) Y) (f : Mor X X) :
    (mk P e).insert f = e.inv ≫ₐ f ▷ₐ P ≫ₐ e.hom := by exact rfl

theorem hom_insert_mk (P : C) (e : IsoA (X ⊗ₒ P) Y) (f : Mor X X) :
    e.hom ≫ₐ (mk P e).insert f = f ▷ₐ P ≫ₐ e.hom :=
  hom_insertRep P e f

@[simp] theorem insert_aid (p : Port X Y) : p.insert (aid X) = aid Y := map_one p.insert

theorem insert_seq (p : Port X Y) (f g : Mor X X) :
    p.insert (f ≫ₐ g) = p.insert f ≫ₐ p.insert g := map_mul p.insert g f

@[simp] theorem insert_inl (f : Mor X X) (Y : C) :
    (inl X Y).insert f = f ▷ₐ Y := by
  simp [inl, insert_mk]

@[simp] theorem insert_inr (X : C) (g : Mor Y Y) :
    (inr X Y).insert g = X ◁ₐ g := by
  apply (tBraid Y X).hom_isIso.cancel_left.mp
  rw [inr, hom_insert_mk, tBraid_nat]

theorem insert_ofIso (e : IsoA X Y) (f : Mor X X) :
    (ofIso e).insert f = e.inv ≫ₐ f ≫ₐ e.hom := by
  apply e.hom_seq_eq_iff.mp
  apply (tRUnit X).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← IsoA.trans_hom, ofIso, hom_insert_mk, IsoA.trans_hom,
    ← Mor.seq_assoc, tRUnit_nat, Mor.seq_assoc]

@[simp] theorem insert_refl (f : Mor X X) : (refl X).insert f = f := by
  simp [refl, insert_ofIso]

theorem insert_trans (p : Port X Y) (q : Port Y Z) (f : Mor X X) :
    (p.trans q).insert f = q.insert (p.insert f) := by
  cases p with | mk P a =>
  cases q with | mk Q b =>
  rw [trans_mk]
  let e := (tAssoc X P Q).symm.trans ((a.tensor (.refl Q)).trans b)
  apply e.hom_isIso.cancel_left.mp
  rw [hom_insert_mk]
  simp only [e, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom, Mor.seq_assoc,
    hom_insert_mk]
  have h := tAssoc_inv_nat f (aid P) (aid Q)
  rw [tMap_aid] at h
  rw [← Mor.seq_assoc, h, Mor.seq_assoc]
  congr 1
  rw [← Mor.seq_assoc, ← wr_seq, ← hom_insert_mk, wr_seq, Mor.seq_assoc]

theorem insert_map {D : Ac} [Tensor D] (p : Port X Y) (F : TFun C D) (f : Mor X X) :
    (p.map F).insert (F.map f) = F.map (p.insert f) := by
  cases p with | mk P a =>
  apply ((F.mul X P).trans (F.iso a)).hom_isIso.cancel_left.mp
  rw [map_mk, hom_insert_mk, IsoA.trans_hom, show (F.iso a).hom = F.map a.hom from rfl]
  have h := F.mul_nat f (aid P)
  rw [F.map_aid] at h
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc,
    ← F.map_seq, ← F.map_seq, hom_insert_mk]

/-- Insert an automorphism along a port. -/
@[expose] def insertIso (p : Port X Y) (e : IsoA X X) : IsoA Y Y where
  hom := p.insert e.hom
  inv := p.insert e.inv
  hom_inv := by rw [← insert_seq, e.hom_inv, insert_aid]
  inv_hom := by rw [← insert_seq, e.inv_hom, insert_aid]

@[simp] theorem insertIso_hom (p : Port X Y) (e : IsoA X X) :
    (p.insertIso e).hom = p.insert e.hom := rfl

@[simp] theorem insertIso_inv (p : Port X Y) (e : IsoA X X) :
    (p.insertIso e).inv = p.insert e.inv := rfl

theorem insertIso_symm (p : Port X Y) (e : IsoA X X) :
    p.insertIso e.symm = (p.insertIso e).symm := rfl

@[simp] theorem insertIso_id (p : Port X Y) :
    p.insertIso (.refl X) = .refl Y :=
  IsoA.ext (insert_aid p)

theorem insertIso_seq (p : Port X Y) (e d : IsoA X X) :
    p.insertIso (e.trans d) = (p.insertIso e).trans (p.insertIso d) :=
  IsoA.ext (insert_seq ..)

@[simp] theorem insertIso_inl (e : IsoA X X) (Y : C) :
    (inl X Y).insertIso e = e.tensor (.refl Y) :=
  IsoA.ext (insert_inl ..)

@[simp] theorem insertIso_inr (X : C) (e : IsoA Y Y) :
    (inr X Y).insertIso e = (IsoA.refl X).tensor e :=
  IsoA.ext (insert_inr ..)

theorem insertIso_ofIso (a : IsoA X Y) (e : IsoA X X) :
    (ofIso a).insertIso e = a.symm.trans (e.trans a) :=
  IsoA.ext (insert_ofIso ..)

@[simp] theorem insertIso_refl (e : IsoA X X) :
    (refl X).insertIso e = e := IsoA.ext (insert_refl ..)

theorem insertIso_trans (p : Port X Y) (q : Port Y Z) (e : IsoA X X) :
    (p.trans q).insertIso e = q.insertIso (p.insertIso e) :=
  IsoA.ext (insert_trans ..)

theorem insertIso_map {D : Ac} [Tensor D] (p : Port X Y) (F : TFun C D) (e : IsoA X X) :
    (p.map F).insertIso (F.iso e) = F.iso (p.insertIso e) :=
  IsoA.ext (insert_map ..)

end OAI.NumberTheory.Langlands.Port

