module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Shadow

/-!
# Proxy follows a slab
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory DG

variable {I ι κ : Type} {L : Lab ι} {M : Lab κ} {U : UFrame I}
    {V : I → Venue L} {W : I → Venue M}
    {A B : DGCat.{0}}

variable {f : A ⟶ (mix U V).C} {x : A.Obj} {y : ∀ i, (V i).C.Obj}

def objSq {C D : DGCat.{0}} {a : A ⟶ B} {b : B ⟶ D}
    {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d) (x : A.Obj) :
    b.h.obj (a.h.obj x) ≅ d.h.obj (c.h.obj x) :=
  (DMap.objComp a b x).symm ≪≫
    eqToIso (congrArg (fun (f : A ⟶ D) => f.h.obj x) e) ≪≫ DMap.objComp c d x

variable {g : B ⟶ (mix U W).C}

lemma Shadow.moveVia {t : A ⟶ B} {s : ∀ i, (V i).C ⟶ (W i).C}
    {m : (mix U V).C ⟶ (mix U W).C}
    (h : Shadow U V f x y) (e : t ≫ g = f ≫ m)
    (p : (Catalog.family U V).bup.Via (Catalog.family U W).bup id s m) :
    Shadow U W g (t.h.obj x) (fun i => (s i).h.obj (y i)) := by
  obtain ⟨r, ⟨j⟩, jr⟩ := h
  obtain ⟨k, krow, tall⟩ := p
  let X := (Catalog.family U V).bup
  let Y := (Catalog.family U W).bup
  refine ⟨k.h.obj r, ⟨?_⟩, jr.mono ?_⟩
  · exact objSq e x ≪≫ m.h.mapIso (j ≪≫ (DMap.objMk X.q r).symm) ≪≫
      objSq tall.symm r ≪≫ DMap.objMk Y.q _
  · rintro i ⟨u⟩
    exact ⟨((Y.eval i).hArr.app _).symm ≪≫ objSq (krow i) r ≪≫
      (s i).h.mapIso ((X.eval i).hArr.app _ ≪≫ u)⟩

lemma Shadow.move [Price.InitialAPI] [BookLaw] {t : A ⟶ B} {s : ∀ i, (V i).C ⟶ (W i).C}
    (h : Shadow U V f x y) (p : Slab U V W t f g s) :
    Shadow U W g (t.h.obj x) (fun i => (s i).h.obj (y i)) :=
  h.moveVia p.eq p.cheap.via

lemma Shadow.iso {x' : A.Obj} (h : Shadow U V f x y) (i : x ≅ x') :
    Shadow U V f x' y := by
  obtain ⟨r, ⟨j⟩, jr⟩ := h
  exact ⟨r, ⟨f.h.mapIso i.symm ≪≫ j⟩, jr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
