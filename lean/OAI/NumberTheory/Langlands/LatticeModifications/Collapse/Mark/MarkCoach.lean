module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.BUP.Issue

/-!
# Backing passes to traces

Uses the same assembly trick as `TraceAdds`:
if arrows are identified up to target iso almost everywhere,
so are their quotients.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG _root_.Filter

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false
section

variable {C : DGCat.{0}}

private def EqArr {x y z : C.Obj} (f : x ⟶ y) (g : x ⟶ z) : Prop :=
  ∃ i : y ≅ z, f ≫ i.hom = g

private theorem EqArr.symm {x y z : C.Obj} {f : x ⟶ y} {g : x ⟶ z} :
    EqArr f g → EqArr g f := by
  rintro ⟨i,rfl⟩
  exact ⟨i.symm,by simp⟩

private theorem EqArr.trans {x y z w : C.Obj} {f : x ⟶ y} {g : x ⟶ z} {h : x ⟶ w} :
    EqArr f g → EqArr g h → EqArr f h := by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i ≪≫ j,by simp⟩


private lemma EqArr.map {D : DGCat.{0}} {x y z : C.Obj}
    {f : x ⟶ y} {g : x ⟶ z} (e : EqArr f g) (F : C.Obj ⥤ D.Obj) :
    EqArr (F.map f) (F.map g) := by
  obtain ⟨i,rfl⟩ := e
  exact ⟨F.mapIso i,(F.map_comp ..).symm⟩

private lemma EqArr.along {D : DGCat.{0}} {F G : C.Obj ⥤ D.Obj}
    {m : Mark D} {x y : C.Obj} {f : x ⟶ y}
    (e : EqArr (F.map f) (m.arrow _)) (i : F ≅ G) :
    EqArr (G.map f) (m.arrow _) := by
  obtain ⟨k,t⟩ := e
  refine ⟨(i.app y).symm ≪≫ k ≪≫ m.h.mapIso (i.app x),?_⟩
  change _ ≫ i.inv.app y ≫ k.hom ≫ m.h.map (i.hom.app x) = _
  rw [i.inv.naturality_assoc,← Category.assoc _ k.hom,t,← m.naturality]
  simp

private lemma EqArr.carry {D : DGCat.{0}} {a : Mark C} {b : Mark D} {F : C.Obj ⥤ D.Obj}
    {x y : C.Obj} (e : EqArr (F.map (a.arrow x)) (b.arrow _)) (i : x ≅ y) :
    EqArr (F.map (a.arrow y)) (b.arrow _) := by
  obtain ⟨k,t⟩ := e
  refine ⟨F.mapIso (a.h.mapIso i.symm) ≪≫ k ≪≫ b.h.mapIso (F.mapIso i),?_⟩
  change _ ≫ F.map (a.h.map i.inv) ≫ k.hom ≫ b.h.map (F.map i.hom) = _
  rw [← F.map_comp_assoc, ← a.naturality, F.map_comp_assoc, ← Category.assoc _ k.hom,
    t,← b.naturality,← F.map_comp_assoc]
  simp

end
variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  (s : K.EventuallyExact (D := K.cat.triCat) K.q.h)

include s in
private theorem EqArr.assemble {x y z : K.pre.Obj} (f : x ⟶ y) (g : x ⟶ z)
    (h : ∀ᶠ i in U.f, EqArr ((K.eval i).h.map f) ((K.eval i).h.map g)) :
    EqArr (K.q.h.map f) (K.q.h.map g) := by
  obtain ⟨k,l⟩ := K.assemble_hom (X := y) (Y := z)
    (p := fun i k => IsIso k ∧ (K.eval i).h.map f ≫ k = (K.eval i).h.map g)
    (h.mono fun i ⟨a,b⟩ => ⟨a.hom,(inferInstanceAs (IsIso a.hom)),b⟩)
  have := s.map_isIso (f := k) (l.mono fun _ t => t.1)
  refine ⟨asIso (K.q.h.map k), ?_⟩
  rw [asIso_hom,← K.q.h.map_comp]
  exact s.map_eq (l.mono fun _ t => (Functor.map_comp ..).trans t.2)

variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] {L : BUP U D}

public lemma Trace.backsMap {m : ∀ i, Mark (C i)} {n : ∀ i, Mark (D i)}
    {a : Mark K.cat} {b : Mark L.cat}
    (h : Trace K m a) (k : Trace L n b)
    (v : K.Valid) (w : L.Valid) (t : L.Thin)
    {f : ∀ i, C i ⟶ D i} {F : K.cat ⟶ L.cat} (p : K.Via L id f F)
    (r : ∀ᶠ i in U.f, (m i).BacksMap (n i) (f i)) :
    a.BacksMap b F := by
  obtain ⟨g,u,j⟩ := p
  let e : g.h ⋙ L.q.h ≅ K.q.h ⋙ F.h :=
    Functor.isoWhiskerLeft _ (DMap.hMk _).symm ≪≫
    (DMap.hComp _ _).symm ≪≫ eqToIso (congrArg DMap.h j) ≪≫ DMap.hComp _ _ ≪≫
    Functor.isoWhiskerRight (DMap.hMk _) _
  let d (i) : g.h ⋙ (L.eval i).h ≅ (K.eval i).h ⋙ (f i).h :=
    Functor.isoWhiskerLeft _ (L.eval i).hArr.symm ≪≫
    (DMap.hComp _ _).symm ≪≫ eqToIso (congrArg DMap.h (u i)) ≪≫ DMap.hComp _ _ ≪≫
    Functor.isoWhiskerRight (K.eval i).hArr _
  intro X
  obtain ⟨x,⟨l⟩⟩ := v.exists_rep X
  obtain ⟨y,s,E,M⟩ := h x
  obtain ⟨z,q,H,N⟩ := k (g.h.obj x)
  refine EqArr.carry ?_ l
  refine EqArr.trans ((EqArr.symm E).map F.h) (EqArr.along (f := s) (G := K.q.h ⋙ F.h) ?_ e)
  refine EqArr.trans ?_ H
  apply EqArr.assemble (w.evExact t) (g.h.map s)
  filter_upwards [r,M,N] with i R A B
  exact EqArr.trans
    (EqArr.along (f := s) (G := g.h ⋙ (L.eval i).h)
      (F := (K.eval i).h ⋙ (f i).h) (EqArr.trans (EqArr.map A (f i).h) (R _)) (d i).symm)
    (EqArr.symm B)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
