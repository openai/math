module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NMotivated
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # The Segre embedding of projective varieties -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

namespace SP

open Limits PSpace

variable {X Y Z T : SP}

lemma proper (f : X.alg ⟶ Y.alg) : IsProper f.hom := by
  have := IsProjective.isProper Y.alg.π
  rw [← IsProper.comp_iff (g := Y.alg.π), f.over]
  exact IsProjective.isProper _

lemma prod_closed (f : X.alg ⟶ Z.alg) (g : Y.alg ⟶ T.alg)
    (hf : IsClosedImmersion f.hom) (hg : IsClosedImmersion g.hom) :
    IsClosedImmersion (SFT.prodMap f g).hom := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨proper (X := X.prod Y) (Y := Z.prod T) _, ⟨?_⟩⟩
  intro W a b h
  apply (SFT.prod_pb X.alg Y.alg).hom_ext
  · rw [← cancel_mono f.hom, Category.assoc, Category.assoc,
      ← SFT.comp_hom, ← SFT.prodMap_fst, SFT.comp_hom, ← Category.assoc,
      h, Category.assoc]
  · rw [← cancel_mono g.hom, Category.assoc, Category.assoc,
      ← SFT.comp_hom, ← SFT.prodMap_snd, SFT.comp_hom, ← Category.assoc,
      h, Category.assoc]

section

variable (ι κ : Type) [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

local notation "P" => projectiveSpace ι
local notation "Q" => projectiveSpace κ

/-- Segre on relative projective spaces. -/
def spaceSegre : ((P).prod Q).alg ⟶ (projectiveSpace (ι × κ)).alg :=
  relLift _ (Limits.prod.lift (((P).fst Q).hom ≫ relSnd _ _)
    (((P).snd Q).hom ≫ relSnd _ _) ≫ segre ι κ)

set_option backward.isDefEq.respectTransparency.types false in
lemma closed_spaceSegre : IsClosedImmersion (spaceSegre ι κ).hom := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨proper _, ⟨?_⟩⟩
  intro W a b h
  have he := h =≫ (projectiveSpace (ι × κ)).alg.π
  simp only [Category.assoc, SFT.Hom.over] at he
  have hs := h =≫ relSnd _ _
  simp only [Category.assoc, spaceSegre] at hs
  erw [relLift_snd, ← Category.assoc, ← Category.assoc b _ (segre ι κ),
    cancel_mono] at hs
  have hs1 := hs =≫ Limits.prod.fst
  have hs2 := hs =≫ Limits.prod.snd
  rw [Category.assoc, Category.assoc, Limits.prod.lift_fst] at hs1
  rw [Category.assoc, Category.assoc, Limits.prod.lift_snd] at hs2
  refine (SFT.prod_pb (P).alg (Q).alg).hom_ext
    ((rel_pb ι _).hom_ext ?_ ?_)
    ((rel_pb κ _).hom_ext ?_ ?_)
  · erw [Category.assoc, Category.assoc, SFT.Hom.over]
    exact he
  · erw [Category.assoc, Category.assoc]
    exact hs1
  · erw [Category.assoc, Category.assoc, SFT.Hom.over]
    exact he
  · erw [Category.assoc, Category.assoc]
    exact hs2

end

set_option backward.isDefEq.respectTransparency.types false in
/-- Segre projective embedding on a product. -/
def Emb.segre (e : X.Emb) (f : Y.Emb) : (X.prod Y).Emb where
  ι := e.ι × f.ι
  map := SFT.prodMap e.map f.map ≫ spaceSegre e.ι f.ι
  closed := by
    rw [SFT.comp_hom]
    exact MorphismProperty.comp_mem (@IsClosedImmersion) _ _
      (prod_closed e.map f.map e.closed f.closed) (closed_spaceSegre e.ι f.ι)

end SP

end OAI.NumberTheory.Transcendence.MixedTate.Andre
