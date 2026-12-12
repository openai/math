module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSite

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Valuation pairs

Building blocks of the primitive comparison theorem used to construct
p-adic periods in the proof of G and of V-period in paper 1.
A valuation pair consists of two comparable valuations of one algebraically
closed field. The more refined valuation will model a 'closed' specialization,
the other one marks a characteristic zero generization (not necessarily the
generic point of the valuation ring). Recording this mark allows a direct
primitive comparison for open varieties; it also supplies the strict
functoriality on Godement cochains needed for comparison applied to pairs.

This file defines valuation pairs and their points in the algebraic geometry
setting. It also collects some facts about arrows of schemes, in particular
finiteness properties needed to set up the site.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
lemma LocallyOfFinitePresentation.of_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : LocallyOfFinitePresentation (f ≫ g)] [hg : LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  wlog h : IsAffine Z generalizing X Y Z
  · apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
        _ (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))).mpr
    intro U
    have H := IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) hfg U.1
    rw [morphismRestrict_comp] at H
    exact @this _ _ _ _ _ H
      (IsZariskiLocalAtTarget.restrict (P := @LocallyOfFiniteType) hg U.1)
      inferInstance
  constructor
  intro U hU V hV e
  have hZ : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top _
  apply RingHom.FinitePresentation.of_comp_finiteType (g.appLE ⊤ U le_top).hom
  · erw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    exact LocallyOfFinitePresentation.finitePresentation_appLE _ hZ hV _
  · exact LocallyOfFiniteType.finiteType_appLE _ hZ hU _

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

/-- Scheme pairs. We temporarily allow any scheme morphism `U → Y`, not
necessarily an open immersion, so the site will be functorial in this
category. -/
abbrev PairScheme := Arrow Scheme.{0}

/-- Two valuation rings with inclusion on an algebraically closed field. -/
structure ValPair where
  K : Type
  [field : Field K]
  [algclosed : IsAlgClosed K]
  small : ValuationSubring K
  large : ValuationSubring K
  le : small ≤ large

attribute [instance] ValPair.field ValPair.algclosed

/-- The pair of spectra. -/
def ValPair.arrow (p : ValPair) : PairScheme :=
  Arrow.mk <| Spec.map <| CommRingCat.ofHom <|
    @Subring.inclusion _ _ p.small.toSubring p.large.toSubring p.le

/-- Points probing a scheme-pair by a pair of valuations. -/
abbrev ValPoint (X : PairScheme) := OverPoint ValPair.arrow X

/-- Primitive comparison base pair attached to a valuation ring, taking
generic fiber. -/
def valBase {K : Type} [Field K] (A : ValuationSubring K) : PairScheme :=
  Arrow.mk <| Spec.map <| CommRingCat.ofHom A.subtype

/-- Locally finitely presented morphisms of pairs. -/
def pairLFP : MorphismProperty PairScheme :=
  MorphismProperty.inverseImage (@LocallyOfFinitePresentation) Arrow.leftFunc ⊓
  MorphismProperty.inverseImage (@LocallyOfFinitePresentation) Arrow.rightFunc

lemma pairLFP_iff {X Y : PairScheme} (f : X ⟶ Y) :
    pairLFP f ↔ LocallyOfFinitePresentation f.left ∧ LocallyOfFinitePresentation f.right :=
  Iff.rfl

section

variable {C : Type*} [Category* C] {J : Type*} [Category* J] [HasLimitsOfShape J C]

instance (priority := low) :
    PreservesLimitsOfShape J (Arrow.leftFunc : Arrow C ⥤ _) where
  preservesLimit {F} := by
    change PreservesLimit (F : J ⥤ Comma (𝟭 C) (𝟭 C)) (Comma.fst ..)
    refine preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) ?_
    exact limit.isLimit _

instance (priority := low) :
    PreservesLimitsOfShape J (Arrow.rightFunc : Arrow C ⥤ _) where
  preservesLimit {F} := by
    change PreservesLimit (F : J ⥤ Comma (𝟭 C) (𝟭 C)) (Comma.snd ..)
    refine preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) ?_
    exact limit.isLimit _

end

instance : pairLFP.IsMultiplicative where
  id_mem X := ⟨inferInstanceAs (LocallyOfFinitePresentation (𝟙 X.left)),
    inferInstanceAs (LocallyOfFinitePresentation (𝟙 X.right))⟩
  comp_mem f g hf hg :=
    ⟨MorphismProperty.comp_mem (@LocallyOfFinitePresentation) f.left g.left hf.1 hg.1,
      MorphismProperty.comp_mem (@LocallyOfFinitePresentation) f.right g.right hf.2 hg.2⟩

instance : pairLFP.IsStableUnderBaseChange where
  of_isPullback h h' :=
    ⟨MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
        (h.map Arrow.leftFunc) h'.1,
     MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
        (h.map Arrow.rightFunc) h'.2⟩

private lemma lfp_to_lft {X Y : Scheme} {f : X ⟶ Y} (h : LocallyOfFinitePresentation f) :
    LocallyOfFiniteType f := by infer_instance

instance : pairLFP.HasOfPostcompProperty pairLFP where
  of_postcomp f g hg h := by
    obtain ⟨hgl, hgr⟩ := (pairLFP_iff _).mp hg
    exact ⟨@LocallyOfFinitePresentation.of_comp _ _ _ _ g.left h.1 (lfp_to_lft hgl),
      @LocallyOfFinitePresentation.of_comp _ _ _ _ g.right h.2 (lfp_to_lft hgr)⟩

/-- The valuation-pair site. On sending `X` to this site, the projection
to `X.left` uses the marked coarsening. -/
abbrev ValSite (X : PairScheme) := OverSite pairLFP ValPair.arrow X

end OAI.NumberTheory.Transcendence.Deep
