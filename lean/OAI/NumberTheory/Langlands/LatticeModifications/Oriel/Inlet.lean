module

public import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Inlets

High source and Low cone (one-unit overlap). Compare arrows with the
same target. A display detects whether a high-source arrow lifts
through an inlet, by testing the composite into the cone. Thus it detects
being isomorphic over the common target too.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open CategoryTheory

section
variable {C D : Type*} [Category* C] [Category* D]
variable {X Y Z U V : C}

/-- Isomorphic over the common target. -/
def Same (f : X ⟶ U) (g : Y ⟶ U) : Prop :=
  ∃ i : X ≅ Y, f = i.hom ≫ g

namespace Same

variable {f : X ⟶ U} {g : Y ⟶ U} {k : Z ⟶ U}

@[refl] theorem refl (f : X ⟶ U) : Same f f :=
  ⟨Iso.refl _, (Category.id_comp _).symm⟩

theorem symm (h : Same f g) : Same g f := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i.symm, (Iso.inv_hom_id_assoc ..).symm⟩

theorem trans (h : Same f g) (h' : Same g k) : Same f k := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := h'
  exact ⟨i ≪≫ j, (Category.assoc ..).symm⟩

theorem post (h : Same f g) (a : U ⟶ V) : Same (f ≫ a) (g ≫ a) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i, Category.assoc ..⟩

theorem cancel (a : U ⟶ V) [Mono a] (h : Same (f ≫ a) (g ≫ a)) : Same f g := by
  obtain ⟨i,e⟩ := h
  exact ⟨i, (cancel_mono a).mp (e.trans (Category.assoc ..).symm)⟩

theorem map (h : Same f g) (F : C ⥤ D) : Same (F.map f) (F.map g) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨F.mapIso i, F.map_comp ..⟩

theorem of_iso (F G : C ⥤ D) (i : F ≅ G) (f : X ⟶ U) :
    Same (F.map f ≫ i.hom.app U) (G.map f) :=
  ⟨i.app X, i.hom.naturality f⟩

end Same
end

variable {C D : TriCat.{0}} {X Y U V : C} {f : X ⟶ U} {g : Y ⟶ U} {p : ℝ}

structure Inlet (P : Price C) (p : ℝ) (f : X ⟶ U) : Prop where
  high : P.High p X
  cone : ∃ (V : C) (b : U ⟶ V), C.tri f b ∧ P.Low (p+1) V

namespace Inlet

variable {P : Price C} {Q : Price D} {F : C ⥤ D}

theorem low (h : Inlet P p f) {b : U ⟶ V} (t : C.tri f b) : P.Low (p+1) V := by
  obtain ⟨_,_,a,l⟩ := h.cone
  obtain ⟨i,_⟩ := a.cone_iso t
  exact P.low_iso l i


theorem ext (h : Inlet P p f) (y : P.High p Y)
    {a b : Y ⟶ X} (e : a ≫ f = b ≫ f) : a = b := by
  obtain ⟨_,_,t,l⟩ := h.cone
  exact P.lift_ext t l y e

theorem of_same (h : Inlet P p f) (e : Same f g) : Inlet P p g := by
  obtain ⟨i,rfl⟩ := e
  obtain ⟨V,b,t,l⟩ := h.cone
  exact ⟨P.high_iso h.high i, V, b, t.of_iso i (.refl _) (.refl _), l⟩

theorem map (h : Inlet P p f) (a : P.Display Q F) : Inlet Q p (F.map f) := by
  obtain ⟨_,_,t,l⟩ := h.cone
  exact ⟨a.high h.high, _, _, a.exact t, a.low l⟩

theorem lift (h : Inlet P p f) (a : P.Display Q F) (y : P.High p Y)
    (i : F.obj Y ⟶ F.obj X) (e : F.map g = i ≫ F.map f) :
    ∃ j : Y ⟶ X, g = j ≫ f ∧ F.map j = i := by
  obtain ⟨_,b,t,l⟩ := h.cone
  obtain ⟨j,w⟩ := t.lift (k := g) (a.short_zero y l (by
    rw [F.map_comp,e,Category.assoc,(a.exact t).comp,Limits.comp_zero]))
  exact ⟨_,w.symm,(h.map a).ext (a.high y) ((F.map_comp ..).symm.trans (w ▸ e))⟩


theorem same (h : Inlet P p f) (a : P.Display Q F)
    (e : Same (F.map g) (F.map f)) : Same g f := by
  obtain ⟨i,e⟩ := e
  obtain ⟨j,w,b⟩ := h.lift a
    (a.high_iff.mp (Q.high_iso (a.high h.high) i.symm)) i.hom e
  let := a.reflectsIsomorphisms
  have : IsIso (F.map j) := by rw [b]; infer_instance
  have : IsIso j := isIso_of_reflects_iso j F
  exact ⟨asIso j,w⟩

end Inlet
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
