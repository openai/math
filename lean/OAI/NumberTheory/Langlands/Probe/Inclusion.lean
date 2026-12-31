module

public import OAI.NumberTheory.Langlands.TriCat
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Embedding of triangle categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v

open CategoryTheory Limits TriCat

variable {C : TriCat.{u}} {D : TriCat.{v}}

/-- Exact fully faithful. -/
structure Inclusion (F : C ⥤ D) : Prop where
  exact : Exact F
  bij ⦃X Y : C⦄ : Function.Bijective (F.map (X := X) (Y := Y))

/-- Objectwise essential image. -/
def InIm (F : C ⥤ D) (W : D) : Prop := ∃ X : C, Nonempty (F.obj X ≅ W)

theorem inIm (F : C ⥤ D) (X : C) : InIm F (F.obj X) := ⟨X, ⟨.refl _⟩⟩

theorem InIm.iso {F : C ⥤ D} {W W' : D} (h : InIm F W) (e : W ≅ W') : InIm F W' := by
  obtain ⟨X, ⟨d⟩⟩ := h
  exact ⟨X, ⟨d ≪≫ e⟩⟩

namespace Inclusion

variable {F : C ⥤ D} {X Y Z : C}

theorem zero_of_map (h : Inclusion F) {f : X ⟶ Y} (hf : F.map f = 0) : f = 0 :=
  h.bij.1 (hf.trans h.exact.map_zero.symm)

theorem detect (h : Inclusion F) (hz : IsZero (F.obj X)) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (h.zero_of_map (hz.eq_of_src _ _))

theorem iso (h : Inclusion F) (e : F.obj X ≅ F.obj Y) : Nonempty (X ≅ Y) := by
  obtain ⟨f, hf⟩ := h.bij.2 e.hom
  obtain ⟨g, hg⟩ := h.bij.2 e.inv
  exact ⟨⟨f, g, h.bij.1 (by simp [hf, hg]), h.bij.1 (by simp [hf, hg])⟩⟩

theorem realize (h : Inclusion F) {W : D} (t : D.ext (F.obj X) (F.obj Y) W) :
    ∃ Z : C, C.ext X Y Z ∧ Nonempty (F.obj Z ≅ W) := by
  obtain ⟨f, g, ht⟩ := t
  obtain ⟨f, rfl⟩ := h.bij.2 f
  obtain ⟨Z, _, s⟩ := C.cone f
  exact ⟨Z, s.ext, ((h.exact s).cone_iso ht).nonempty⟩

theorem of_ext (h : Inclusion F) (t : D.ext (F.obj X) (F.obj Y) (F.obj Z)) :
    C.ext X Y Z := by
  obtain ⟨_, s, ⟨e⟩⟩ := h.realize t
  obtain ⟨d⟩ := h.iso e
  exact s.of_iso (.refl _) (.refl _) d

end Inclusion

end OAI.NumberTheory.Langlands.Probe
