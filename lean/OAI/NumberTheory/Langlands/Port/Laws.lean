module

public import OAI.NumberTheory.Langlands.TensorPortBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic

/-! # Category of ports (unbundled) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {W X Y Z : C}

theorem trans_ofIso_mk (e : IsoA X Y) (P : C) (f : IsoA (Y ⊗ₒ P) Z) :
    (ofIso e).trans (mk P f) = mk P ((e.tensor (.refl _)).trans f) := by
  rw [ofIso, trans_mk]
  refine mk_eq_mk.mpr ⟨tLUnit P, ?_⟩
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom]
  rw [← (tAssoc X (tUnit C) P).hom_seq_eq_iff, ← Mor.seq_assoc, tTriangle]
  rw [wr_seq, Mor.seq_assoc]

theorem trans_mk_ofIso (P : C) (e : IsoA (X ⊗ₒ P) Y) (f : IsoA Y Z) :
    (mk P e).trans (ofIso f) = mk P (e.trans f) := by
  rw [ofIso, trans_mk]
  refine mk_eq_mk.mpr ⟨tRUnit P, ?_⟩
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom]
  rw [← (tAssoc X P (tUnit C)).hom_seq_eq_iff, ← Mor.seq_assoc, tAssoc_tRUnit]
  rw [← Mor.seq_assoc, ← tRUnit_nat, Mor.seq_assoc]

@[simp] theorem ofIso_refl (X : C) : ofIso (.refl X) = refl X := rfl

@[simp] theorem refl_trans (p : Port X Y) : (refl X).trans p = p := by
  cases p
  rw [refl, trans_ofIso_mk, IsoA.tensor_refl, IsoA.refl_trans]

@[simp] theorem trans_refl (p : Port X Y) : p.trans (refl Y) = p := by
  cases p
  rw [refl, trans_mk_ofIso, IsoA.trans_refl]

theorem ofIso_trans (e : IsoA X Y) (f : IsoA Y Z) :
    ofIso (e.trans f) = (ofIso e).trans (ofIso f) := by
  rw [ofIso, ofIso, trans_mk_ofIso, IsoA.trans_assoc]

theorem inl_ofIso (e : IsoA (X ⊗ₒ Y) Z) :
    (inl X Y).trans (ofIso e) = mk Y e := by
  rw [inl, trans_mk_ofIso, IsoA.refl_trans]

private theorem inv_pentagon (W X Y Z : C) :
    (tAssoc W X (Y ⊗ₒ Z)).inv ≫ₐ (tAssoc (W ⊗ₒ X) Y Z).inv =
      W ◁ₐ (tAssoc X Y Z).inv ≫ₐ (tAssoc W (X ⊗ₒ Y) Z).inv ≫ₐ (tAssoc W X Y).inv ▷ₐ Z := by
  simpa only [IsoA.trans_inv, IsoA.tensor_inv, IsoA.refl_inv, Mor.seq_assoc]
    using congrArg IsoA.inv (tPentagon_iso W X Y Z).symm

theorem trans_assoc (p : Port W X) (q : Port X Y) (r : Port Y Z) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  obtain ⟨P, f, rfl⟩ := p.exists_mk
  obtain ⟨Q, g, rfl⟩ := q.exists_mk
  obtain ⟨R, h, rfl⟩ := r.exists_mk
  symm
  simp only [trans_mk]
  refine mk_eq_mk.mpr ⟨(tAssoc P Q R).symm, ?_⟩
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom, wr_seq, Mor.seq_assoc]
  have he := tAssoc_inv_nat f.hom (aid Q) (aid R)
  rw [tMap_aid] at he
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, Mor.seq_assoc (_ ◁ₐ _),
    ← inv_pentagon, Mor.seq_assoc]
  rw [← Mor.seq_assoc (tAssoc (W ⊗ₒ P) Q R).inv, ← he, Mor.seq_assoc]

variable {D : Ac} [Tensor D]

theorem map_ofIso (e : IsoA X Y) (F : TFun C D) :
    (ofIso e).map F = ofIso (F.iso e) := by
  symm
  rw [ofIso, ofIso, map_mk]
  refine mk_eq_mk.mpr ⟨F.unit, ?_⟩
  change _ ◁ₐ F.unit.hom ≫ₐ _ ≫ₐ F.map ((tRUnit _).hom ≫ₐ e.hom) =
    (tRUnit (F X)).hom ≫ₐ F.map e.hom
  rw [F.map_seq, ← F.runit, Mor.seq_assoc, Mor.seq_assoc]

@[simp] theorem map_refl (X : C) (F : TFun C D) :
    (refl X).map F = refl (F X) := by
  rw [refl, map_ofIso, refl]
  congr 1
  exact IsoA.ext (F.map_aid X)

theorem map_trans (p : Port X Y) (q : Port Y Z) (F : TFun C D) :
    (p.trans q).map F = (p.map F).trans (q.map F) := by
  obtain ⟨P, f, rfl⟩ := p.exists_mk
  obtain ⟨Q, g, rfl⟩ := q.exists_mk
  symm
  simp only [trans_mk, map_mk]
  refine mk_eq_mk.mpr ⟨F.mul P Q, ?_⟩
  have hh {A B} (e : IsoA A B) : (F.iso e).hom = F.map e.hom := rfl
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom, hh,
    F.map_seq, wr_seq, Mor.seq_assoc]
  have h := F.mul_nat f.hom (aid Q)
  rw [F.map_aid] at h
  rw [← (tAssoc ..).hom_seq_eq_iff, ← Mor.seq_assoc, ← Mor.seq_assoc,
    Mor.seq_assoc (tAssoc ..).hom, ← F.assoc]
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc (F.map _), ← F.map_seq,
    IsoA.hom_inv, F.map_aid, Mor.aid_seq]
  rw [← Mor.seq_assoc (F.mul (X ⊗ₒ P) Q).hom, ← h, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.Port
