module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cube
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered

/-! # Cubes and equifibered transformations

Equifibered transformations (naturality squares are pullbacks) are
used to base-change cubes at the origin. They also detect splittings:
a section at the origin gives a global section of such a transformation.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Cube

variable {J C : Type*} [Category* J] [Category* C]

lemma equifibered_pull {W X Y Z : J ⥤ C} {wx : W ⟶ X} {wy : W ⟶ Y}
    {xz : X ⟶ Z} {yz : Y ⟶ Z}
    (sq : ∀ j, IsPullback (wx.app j) (wy.app j) (xz.app j) (yz.app j))
    (h : NatTrans.Equifibered xz) : NatTrans.Equifibered wy := by
  intro a b f
  refine IsPullback.of_right ?_ (wy.naturality f) (sq b)
  rw [wx.naturality, yz.naturality]
  exact (sq a).paste_horiz (h f)

lemma equifibered_const {Y Z : C} (f : Y ⟶ Z) :
    NatTrans.Equifibered ((Functor.const J).map f) := by
  intro a b g
  change IsPullback (𝟙 Y) f f (𝟙 Z)
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

variable {ι : Type} {X Y : Cube ι ⥤ C}

lemma equifibered_of_stop {τ : Y ⟶ X}
    (h : ∀ a, IsPullback (Y.map (stop a)) (τ.app a) (τ.app empty) (X.map (stop a))) :
    NatTrans.Equifibered τ := by
  intro a b f
  refine IsPullback.of_right ?_ (τ.naturality f) (h b)
  rw [← Y.map_comp, ← X.map_comp]
  exact h a

lemma IsCartesian.of_equifibered (hx : IsCartesian X)
    {τ : Y ⟶ X} (h : NatTrans.Equifibered τ) : IsCartesian Y := by
  intro a b c d ab ac bd cd ha hd
  refine IsPullback.of_bot ?_ (by rw [← Y.map_comp, ← Y.map_comp]; rfl) (h cd)
  rw [τ.naturality, τ.naturality]
  exact (h ab).paste_vert (hx ab ac bd cd ha hd)


def toEmpty (X : Cube ι ⥤ C) : X ⟶ (Functor.const _).obj (X.obj empty) where
  app a := X.map (stop a)
  naturality a b f := (X.map_comp f (stop b)).symm.trans (Category.comp_id (X.map (stop a))).symm

lemma equifibered_toEmpty {τ : Y ⟶ X} (h : NatTrans.Equifibered τ) :
    IsPullback (toEmpty Y) τ ((Functor.const _).map (τ.app empty)) (toEmpty X) :=
  IsPullback.of_forall_isPullback_app (fun a ↦ h (stop a))

/-- Any morphism at the origin extends (up to iso) to an equifibered
transformation. -/
lemma exists_equifibered [HasPullbacks C] (X : Cube ι ⥤ C)
    {U : C} (f : U ⟶ X.obj empty) :
    ∃ (Y : Cube ι ⥤ C) (τ : Y ⟶ X) (e : Y.obj empty ≅ U),
      NatTrans.Equifibered τ ∧ e.hom ≫ f = τ.app empty := by
  have h := (IsPullback.of_hasPullback ((Functor.const _).map f) (toEmpty X)).app
  have w := h empty
  have t : (toEmpty X).app empty = 𝟙 (X.obj empty) := X.map_id _
  rw [t] at w
  have := w.isIso_fst_of_isIso
  refine ⟨_, _, @asIso _ _ _ _ _ this, equifibered_pull h (equifibered_const f), ?_⟩
  exact w.w.trans (Category.comp_id _)

lemma split_pull {W A B Z : C} {wa : W ⟶ A} {wb : W ⟶ B}
    {az : A ⟶ Z} {bz : B ⟶ Z}
    (sq : IsPullback wa wb az bz)
    (f : A ⟶ B) (h : f ≫ bz = az) : IsSplitEpi wa :=
  IsSplitEpi.mk' ⟨sq.lift (𝟙 A) f (by rw [h, Category.id_comp]), sq.lift_fst ..⟩

lemma split_baseChange {W A B Z : C} {wa : W ⟶ A} {wb : W ⟶ B}
    {az : A ⟶ Z} {bz : B ⟶ Z}
    (sq : IsPullback wa wb az bz)
    (h : IsSplitEpi bz) : IsSplitEpi wa :=
  split_pull sq (az ≫ section_ bz) (by simp)

lemma split_of_equifibered {τ : Y ⟶ X} (h : NatTrans.Equifibered τ)
    (hτ : IsSplitEpi (τ.app empty)) : IsSplitEpi τ :=
  split_baseChange (equifibered_toEmpty h).flip inferInstance

lemma iso_of_equifibered {τ : Y ⟶ X} (h : NatTrans.Equifibered τ)
    (hτ : IsIso (τ.app empty)) : IsIso τ :=
  (equifibered_toEmpty h).flip.isIso_fst_of_isIso

abbrev leg (X : Cube ι ⥤ C) (i : ι) := X.map (stop (one i))

lemma IsCartesian.equifibered_hinge (h : IsCartesian X) (i : ι) :
    NatTrans.Equifibered (Functor.whiskerRight (hinge i) X) :=
  fun _ _ f ↦ (h.hinge_sq i f).flip

lemma IsCartesian.split_hinge (h : IsCartesian X) (i : ι) (hs : IsSplitEpi (leg X i)) :
    IsSplitEpi (Functor.whiskerRight (hinge i) X) :=
  split_of_equifibered (h.equifibered_hinge i) hs

lemma IsCartesian.iso_hinge (h : IsCartesian X) (i : ι) (hs : IsIso (leg X i)) :
    IsIso (Functor.whiskerRight (hinge i) X) :=
  iso_of_equifibered (h.equifibered_hinge i) hs

lemma IsCartesian.split_upper (h : IsCartesian X) (i : ι) (j : Rest i)
    (hs : IsSplitEpi (leg X j.1)) :
    IsSplitEpi (leg (upper i ⋙ X) j) :=
  split_baseChange (h.equifibered_hinge i (stop (one j))) hs

end OAI.NumberTheory.Transcendence.Cube
