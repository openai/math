module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee
public import OAI.NumberTheory.Langlands.DG.DGPlay

/-! # Seeing an arrow across two viewers -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open _root_.CategoryTheory DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


section
variable {C D E : Type} [Category C] [Category D] [Category E]
variable {F : C ⥤ D} {x : C} {y : D} {a b : E}

/-- Reading a comparison: two viewers at x and y have frames evaluating
at a,b. Source door i, comparison of displayed payloads d. -/
def Sees (i : F.obj x ≅ y) (V : C ⥤ E) (W : D ⥤ E)
    (p : V.obj x ≅ a) (q : W.obj y ≅ b) (d : a ≅ b) :=
  ∃ u : F ⋙ W ≅ V,
    u.hom.app x ≫ p.hom = W.map i.hom ≫ q.hom ≫ d.inv

variable {i : F.obj x ≅ y} {V V' : C ⥤ E} {W W' : D ⥤ E}
variable {p : V.obj x ≅ a} {q : W.obj y ≅ b} {d : a ≅ b}

lemma Sees.of_iso (l : V' ≅ V) (r : W' ≅ W)
    (h : Sees i V' W' (l.app x ≪≫ p) (r.app y ≪≫ q) d) :
    Sees i V W p q d := by
  obtain ⟨u,e⟩ := h
  refine ⟨Functor.isoWhiskerLeft _ r.symm ≪≫ u ≪≫ l,?_⟩
  simp only [Iso.trans_hom, Iso.app_hom,Category.assoc] at e
  change ((r.app _).inv ≫ u.hom.app x ≫ l.hom.app x) ≫ _ = _
  erw [Category.assoc,Iso.inv_comp_eq,Category.assoc,e,NatTrans.naturality_assoc]
  rfl


end

section
variable {C D E E' : Ac.{0}} {x : C} {y : D} {a b : E}

def Spots (m : Matinee x y) (V : AF C E) (W : AF D E)
    (p : IsoA (V x) a) (q : IsoA (W y) b) (d : IsoA a b) :=
  m.Displays V W (p.trans (d.trans q.symm))

variable {m : Matinee x y} {V : AF C E} {W : AF D E}
variable {p : IsoA (V x) a} {q : IsoA (W y) b} {d : IsoA a b}

lemma Spots.post (t : AF E E') (h : Spots m V W p q d) :
    Spots m (V.seq t) (W.seq t) (t.iso p) (t.iso q) (t.iso d) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.post t,?_⟩
  change t.map (u.app _).hom ≫ₐ t.map _ =
    t.map p.hom ≫ₐ t.map d.hom ≫ₐ t.map q.inv
  erw [← AF.map_seq,e,IsoA.trans_hom,IsoA.trans_hom,t.map_seq,t.map_seq]
  rfl

lemma Spots.adjust {a' b'} (α : IsoA a a') (β : IsoA b b') {d' : IsoA a' b'}
    (e : d.hom ≫ₐ β.hom = α.hom ≫ₐ d'.hom)
    (h : Spots m V W p q d) :
    Spots m V W (p.trans α) (q.trans β) d' := by
  unfold Spots at *
  convert h using 1
  apply IsoA.ext
  simp only [IsoA.trans_hom,IsoA.symm_hom,IsoA.trans_inv,Mor.seq_assoc]
  rw [← Mor.seq_assoc α.hom, ←e,Mor.seq_assoc, IsoA.hom_inv_seq]


end

section
variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
variable {F : C.Obj ⥤ D.Obj} [F.Additive] {x : C.Obj} {y : D.Obj} {a b : E.Obj}
variable {i : F.obj x ≅ y} {V : C.Obj ⥤ E.Obj} {W : D.Obj ⥤ E.Obj}
variable [V.Additive] [W.Additive]
variable {p : V.obj x ≅ a} {q : W.obj y ≅ b} {d : a ≅ b}

lemma Sees.spots (h : Sees i V W p q d) :
    Spots (C := C.triCat.ac) (D := D.triCat.ac) (x := x) (y := y) ⟨acFunctor F,acIso i⟩
      (acFunctor V) (acFunctor W) (acIso p) (acIso q) (acIso d) := by
  obtain ⟨u,e⟩ := h
  refine ⟨⟨fun x => acIso (u.symm.app x), fun f => u.inv.naturality f⟩,?_⟩
  change (u.app x).inv ≫ W.map i.hom = p.hom ≫ d.hom ≫ q.inv
  erw [Iso.inv_comp_eq,←Category.assoc,Iso.app_hom,e]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]


end

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
