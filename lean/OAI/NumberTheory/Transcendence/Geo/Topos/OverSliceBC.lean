module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSlice
public import OAI.NumberTheory.Transcendence.Geo.Topos.SliceBC

/-!
# Base change along charts

On a point-tested site, BC holds when pulling back along a chart.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.OverSite

open CategoryTheory CategoryTheory.Limits Function
open Sh OverPoint

universe u

variable {C : Type u} [Category.{0} C] [HasPullbacks C]
  (P : MorphismProperty C)
  [P.IsMultiplicative] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
  {ι : Type u} (Z : ι → C)
  {X Y X' Y' : C} {j : X' ⟶ X} {i : Y' ⟶ Y} {g : X' ⟶ Y'} {f : X ⟶ Y}

lemma map_square (s : CommSq j g f i) :
    (map P Z i).comp (map P Z g) = (map P Z f).comp (map P Z j) := by
  rw [← map_comp, ← map_comp, s.w]

lemma map_cart (s : IsPullback j g f i) :
    (map P Z i).comp (map P Z g) = (map P Z f).comp (map P Z j) :=
  map_square P Z s.toCommSq

section
variable {P} (V : OverChart P Y) {g : X' ⟶ V.left}

lemma tautPiece_bc_app (s : CommSq j g f V.hom) (p : OverPoint Z X') :
    ((tautPiece Z V).bc (map_square P Z s)).app p () =
      (p.taut j).map s.flip := by
  have e := (tautPiece Z V).bc_total (map_square P Z s) p ()
  apply Lift.up_injective
  exact congrArg (Lift.sigmaEquiv _) e.symm

omit [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  [P.HasOfPostcompProperty P] in
private lemma bij_total (s : IsPullback j g f V.hom) :
    Bijective (fun p : Σ _ : OverPoint Z X', Unit =>
      (⟨_, (p.1.taut j).map s.flip.toCommSq⟩ :
        Σ x : OverPoint Z X, (x.push f).Lift V.hom)) :=
  (Equiv.sigmaCongrRight (fun x => Lift.equiv x s.flip)).bijective.comp <|
    (Lift.sigmaEquiv j).symm.bijective.comp <|
      bijective_iff_has_inverse.mpr ⟨fun p => ⟨p, ()⟩, fun _ => rfl, fun _ => rfl⟩

lemma isSlice_tautPiece_bc (s : IsPullback j g f V.hom) :
    ((tautPiece Z V).bc (map_cart P Z s)).IsSlice := by
  apply isSlice (P.of_isPullback s.flip V.prop)
  refine (congrArg Bijective ?_).mp (bij_total Z V s)
  funext p
  exact congrArg (Sigma.mk _) (tautPiece_bc_app Z V s.toCommSq _).symm

/-- The tautological piece on a pullback chart, valued in `overSh`. -/
def pullPiece (s : CommSq j g f V.hom) :
    Piece (map P Z j) ((map P Z f).overSh V) (Sh.const (OverSite P Z X') Unit) where
  app p _ := (p.taut j).map s.flip
  map := by
    change (Sheets.const _ Unit).Map ((map P Z j).pullSheets ((map P Z f).over V)) _
    rw [← (map P Z g).pull_const, ← (map P Z f).pull_chart]
    intro _ _ h
    exact (((tautPiece Z V).bc (map_square P Z s)).map h).congr (fun p _ => tautPiece_bc_app Z V s p)

lemma isSlice_pullPiece (s : IsPullback j g f V.hom) :
    (pullPiece Z V s.toCommSq).IsSlice :=
  isSlice (P.of_isPullback s.flip V.prop) (bij_total Z V s)

end

variable (s : IsPullback j g f i) (hi : P i) (A : CxSh (OverSite P Z X))

include hi

lemma push_bc_chart :
    Geom.PushBaseChange (map_cart P Z s) A :=
  (isSlice_tautPiece Z ⟨Y',i,hi⟩).push_bc _ (isSlice_tautPiece_bc Z ⟨Y',i,hi⟩ s)
    (fun _ => ⟨()⟩) A

lemma isPull_bc_chart :
    (Geom.bcArrow (map_cart P Z s) A).IsPull :=
  (isSlice_tautPiece Z ⟨Y',i,hi⟩).bc_isPull _ (isSlice_tautPiece_bc Z ⟨Y',i,hi⟩ s)
    (fun _ => ⟨()⟩) A

lemma bc_chart :
    Geom.BaseChange (map_cart P Z s) A :=
  fun p => Cx.Hom.qiso_of_bijective _ (isPull_bc_chart P Z s hi A p)

end OAI.NumberTheory.Transcendence.OverSite
