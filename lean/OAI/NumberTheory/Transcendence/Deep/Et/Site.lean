module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverPoint
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The small étale site, pointed

This is an `OverSite`: charts are étale schemes as in Mathlib's `X.Etale`
(repackaged lightly to avoid semireducible type equalities); points are
geometric points with values in algebraically closed fields.

Use `EtSite X` to construct the site. A lift `t : (EtSite X).ptOver U x` is
also written `t : x.Lift U.hom`, giving a geometric point `t.up` of
`U.left` with the very same field as `x`.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- A point value field for the étale site. -/
structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]

attribute [instance] EtField.field EtField.closed

abbrev EtField.sp (k : EtField) := Sp k.carrier

abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X

end OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X

abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩

abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X

instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory

abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

instance (U : X.EtChart) : Etale U.hom := U.prop

instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale (f.left ≫ V.hom) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom

namespace OverPoint

variable (x : X.GeomPt)

abbrev Ω := x.idx.carrier

abbrev pt : X.pt x.Ω := ⟨x.hom⟩

/-- Underlying point of the scheme. -/
def center : X := x.hom default

@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl

@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)

def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x⟩

@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)

lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩

@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up

section
variable (f : Y ⟶ X) [Etale f]

lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩

lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩

end

set_option backward.isDefEq.respectTransparency false in
/-- Relative analogue of `isPullback_equalizer_prod`. -/
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : f ≫ p = g ≫ p) :
    IsPullback (equalizer.ι f g) (equalizer.ι f g ≫ f)
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext <;> simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : a ≫ f = b := by simpa using congr($w ≫ pullback.fst p p)
    have e' : a ≫ g = b := by simpa using congr($w ≫ pullback.snd p p)
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩

lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : f ≫ p = g ≫ p) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance

lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩

lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : f ≫ p = g ≫ p) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)

end OverPoint

end OAI.NumberTheory.Transcendence
