module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeTop
public import OAI.NumberTheory.Transcendence.Lefschetz.An
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Lefschetz.AnCart
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Cubical étale descent on Betti cohomology -/

@[expose] public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cube
open Betti

variable {S : Scheme.{0}}

def etaleSurj : MorphismProperty (SFT S) :=
  fun _ _ f ↦ Etale f.hom ∧ Surjective f.hom

instance : (etaleSurj (S := S)).IsMultiplicative where
  id_mem _ := by constructor <;> simp only [SFT.id_hom] <;> infer_instance
  comp_mem _ _ := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    constructor <;> rw [SFT.comp_hom] <;> infer_instance

instance : (etaleSurj (S := S)).IsStableUnderBaseChange where
  of_isPullback := by
    intro _ _ _ _ g f fst snd sq h
    have pb := SFT.isPullback_hom sq
    exact ⟨MorphismProperty.of_isPullback pb h.1, MorphismProperty.of_isPullback pb h.2⟩

variable (s : S.pt ℂ)

private lemma isLocalHomeomorph_rel {X Y : SFT S} (f : X ⟶ Y) [Etale f.hom] :
    IsLocalHomeomorph (f.pt : X.pt s → _) := by
  have h : TopCart (f.pt : X.pt s → _) Subtype.val Subtype.val f.hom.pt := by
    refine (TopCart.of_isEmbedding .subtypeVal .subtypeVal f.hom.continuous_pt (fun _ ↦ rfl) ?_).flip
    rintro x ⟨y,hy⟩
    exact ⟨⟨x, by rw [← f.pt_over, ← hy]; exact y.prop⟩,rfl⟩
  exact h.isLocalHomeomorph_f f.hom.isLocalHomeomorph_pt

private lemma local_section {X Y : SFT S} (f : X ⟶ Y) (hf : etaleSurj f) (y : Y.pt s) :
    ∃ u : Set (Y.pt s), y ∈ u ∧ IsOpen u ∧ ∃ g : C(u,X.pt s), ∀ z, f.pt (g z) = z.val := by
  obtain ⟨he,hs⟩ := hf
  obtain ⟨x,rfl⟩ := f.ac_surjective y
  obtain ⟨e,hx,h⟩ := isLocalHomeomorph_rel s f x
  rw [h]
  exact ⟨_, e.map_source hx, e.open_target,
    ⟨_, e.symm.continuousOn.domRestrict⟩, fun z ↦ e.right_inv z.prop⟩

lemma vanish_etale [Cell.LocalVanishing.{0,0}]
    {ι : Type} [LinearOrder ι] [Fintype ι]
    {X : Cube ι ⥤ SFT S} (hx : IsCartesian X) (hc : ∀ i, etaleSurj (leg X i))
    (A : Type) [AddCommGroup A] (n : ℤ) (hn : n < Fintype.card ι) :
    Subsingleton (((cell X).coh (via (SFT.anFunctor s) A)).H n) := by
  rw [vanish_cell_iff]
  refine vanish_top (X ⋙ SFT.anFunctor s) A ?_ (fun i ↦ local_section s _ (hc i)) n hn
  intro _ _ _ _ ab ac bd cd ha hd
  apply TopCart.isPullback
  exact SFT.topCart_pt (SFT.isPullback_hom (hx ab ac bd cd ha hd)) s

end OAI.NumberTheory.Transcendence.Cube
