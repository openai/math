module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Schematic density, closure

* Maps to schematic images are schematically dominant.
* Lifting and uniqueness against separated and closed maps.
* A criterion for closure to give a model.
-/

public section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  f.ker.ker_subschemeι

namespace IsSchemeTheoreticallyDominant

instance (f : X ⟶ Y) : IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  rw [← f.toImage.ker_imageι, ← IsClosedImmersion.isIso_iff_ker_eq_bot]
  refine IsClosedImmersion.isIso_of_ker_eq _ f.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, f.toImage.ker_imageι, ← Scheme.Hom.ker_comp,
    f.toImage_imageι, f.ker_imageι]

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant (f ≫ g)] :
    IsSchemeTheoreticallyDominant g :=
  ⟨le_bot_iff.mp ((f.le_ker_comp g).trans (f ≫ g).ker_eq_bot.le)⟩

lemma ker_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant f] :
    (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

lemma isIso (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] [IsClosedImmersion f] :
    IsIso f := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

lemma ker_le (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) (e : f ≫ g = h ≫ i) :
    i.ker ≤ g.ker := by
  rw [← ker_comp f g, e]
  exact h.le_ker_comp i

lemma exists_lift (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) [IsClosedImmersion i] (e : f ≫ g = h ≫ i) :
    ∃ j : Y ⟶ W, j ≫ i = g :=
  ⟨_, IsClosedImmersion.lift_fac _ _ (ker_le f g h i e)⟩

attribute [local simp] pullback.lift_fst pullback.lift_snd

/-- Uniqueness of extensions when the codomain is separated. -/
lemma ext {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] (e : f ≫ s = g ≫ s)
    (i : W ⟶ X) [IsSchemeTheoreticallyDominant i] (h : i ≫ f = i ≫ g) : f = g := by
  obtain ⟨l, hl⟩ := exists_lift i (pullback.lift f g e) (i ≫ f) (pullback.diagonal s)
    (by ext <;> simp [h])
  have hl₁ : l = f := by simpa using hl =≫ pullback.fst _ _
  have hl₂ : l = g := by simpa using hl =≫ pullback.snd _ _
  exact hl₁.symm.trans hl₂

/--
If X over S embeds closed into the base change of Y along a flat monomorphism
and is schematically dense in Y (via a quasi-compact map),
then Y is in fact a model of X.
-/
lemma isPullback_of_lift_closed (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f p q u := by
  have hd := of_isPullback (f := f) (g := pullback.fst q u)
    (pX := 𝟙 X) (pY := pullback.lift f p e) (.of_horiz_isIso_mono ⟨by simp⟩)
  have := isIso (pullback.lift f p e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift f p e)) (by simp) (by simp)

end IsSchemeTheoreticallyDominant

/-- If the composite embeds closed and an ambient target is separated,
we may already embed there. -/
lemma IsClosedImmersion.of_comp_sep
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : Y ⟶ S) (q : Z ⟶ S)
    [IsSeparated p] (e : g ≫ q = p) (h : IsClosedImmersion (f ≫ g)) :
    IsClosedImmersion f := by
  subst p
  have := IsSeparated.of_comp g q
  exact IsClosedImmersion.of_comp f g

/--
Let X over S embed closed into the base change of separated Y along a flat mono.
Its schematic closure in Y is a model of X (assuming X→Y quasi-compact).
-/
lemma Scheme.Hom.isPullback_toImage_of_lift_closed
    (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSeparated q]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f.toImage p (f.imageι ≫ q) u := by
  refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simp [e]) ?_
  let g : pullback (f.imageι ≫ q) u ⟶ pullback q u :=
    pullback.lift (pullback.fst _ _ ≫ f.imageι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  refine IsClosedImmersion.of_comp_sep _ g (pullback.snd _ _) (pullback.snd _ _)
    (pullback.lift_snd ..) ?_
  refine Eq.mpr (congrArg IsClosedImmersion ?_) h
  ext <;> simp [g, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]

end AlgebraicGeometry
