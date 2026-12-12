module

public import OAI.NumberTheory.Transcendence.Deep.Et.Detect
public import OAI.NumberTheory.Transcendence.Deep.Et.Square
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushBC
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Statements: local calculations for étale direct image

* Étale and strict-local base change.
* Cohomological direct image for qcqs maps commutes with filtered colimits.
* Integral base change, stalks for finite maps and for radicial integral maps
  (including closed immersions), cohomology pullback for integral universal
  homeomorphisms.

Statements separate to facilitate parallel development/dependency management.
`u` is the coefficient (stalk) universe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry
open Function (Bijective)
open EtSite (map cart)

universe u v
variable {X Y X' Y' : Scheme.{0}}

/-- Direct image commutes with étale base change. For qcqs direct image
and bounded below coefficients, it even commutes with change of base along
maps inducing isomorphisms on strict localizations. -/
class EtLocalBC : Prop where
  etale {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [Etale i] (sq : IsPullback j g f i) (A : CxSh.{_,u} (EtSite X)) :
    (Geom.bcArrow (cart sq) A).IsPull
  push_etale {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [Etale i] (sq : IsPullback j g f i) (A : CxSh.{_,u} (EtSite X)) :
    Geom.PushBaseChange (cart sq) A
  bc {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [StrictUniqueLift i] [QuasiCompact f] [QuasiSeparated f]
    (sq : IsPullback j g f i) {A : CxSh.{_,u} (EtSite X)} (hA : A.BoundedBelow) :
    Geom.BaseChange (cart sq) A
  push_bc {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [StrictUniqueLift i] [QuasiCompact f] [QuasiSeparated f]
    (sq : IsPullback j g f i) (A : CxSh.{_,u} (EtSite X)) :
    Geom.PushBaseChange (cart sq) A

lemma EtLocalBC.bc_etale [EtLocalBC.{u}]
    {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [Etale i] (sq : IsPullback j g f i) (A : CxSh.{_,u} (EtSite X)) :
    Geom.BaseChange (cart sq) A :=
  fun y => Cx.Hom.qiso_of_bijective _ (etale sq A y)

/-- Cohomological direct image for qcqs maps commutes with filtered colimits.
`u` coefficient universe, `v` index universe. -/
class EtRpushContinuous : Prop where
  cont {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{_,u} (EtSite X)} {F : CxSh.{_,u} (EtSite X)}
    (s : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom F)
    (refl : ∀ i, s (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), s (h.trans e) = (s e).comp (s h))
    (comm : ∀ {i j} (h : i ≤ j), (g j).comp (s h) = g i)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (stalk : ∀ p, Cx.IsHColim (fun _ _ h => (s h).app p) (fun i => (g i).app p))
    (y : Y.GeomPt) :
    Cx.IsHColim (fun _ _ h => ((s h).Rpush (map f)).app y)
      (fun i => ((g i).Rpush (map f)).app y)

namespace EtSite

/-- Evaluate along a lift of a geometric point. -/
def pushEval {f : X ⟶ Y} (A : CxSh (EtSite X)) {y : Y.GeomPt} (t : y.Lift f) :
    ((map f).pushCx A).stalk y ⟶ₖ A.stalk t.up :=
  ((map f).counitCx A).appAt t.push_up

lemma pushEval_taut (f : X ⟶ Y) (A : CxSh (EtSite X)) (x : X.GeomPt) :
    pushEval A (x.taut f) = ((map f).counitCx A).app x := rfl

end EtSite

/-- Base change and stalk formulas for integral maps; no torsion required. -/
class EtIntegralBC : Prop where
  push_bc {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [IsIntegralHom f] (sq : IsPullback j g f i) (A : CxSh.{_,u} (EtSite X)) :
    Geom.PushBaseChange (cart sq) A
  pushToR {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]
    {A : CxSh.{_,u} (EtSite X)} (hA : A.BoundedBelow) :
    ((map f).pushToR A).Qiso
  finite {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (A : CxSh.{_,u} (EtSite X)) (y : Y.GeomPt) [IsAlgClosed y.Ω] (i : ℤ) :
    Bijective (fun v (t : y.Lift f) => (EtSite.pushEval A t).f i v)
  counit {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f]
    (A : CxSh.{_,u} (EtSite X)) :
    ((map f).counitCx A).IsPull
  outside {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]
    (A : CxSh.{_,u} (EtSite X)) {y : Y.GeomPt} (hy : y.center ∉ Set.range f) (i : ℤ) :
    Subsingleton ((((map f).pushCx A).stalk y).E i)
  compare {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {A : CxSh.{_,u} (EtSite Y)} (hA : A.BoundedBelow) :
    (map f).Compare A

namespace EtIntegralBC

lemma bc [EtIntegralBC.{u}]
    {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [IsIntegralHom f] (sq : IsPullback j g f i)
    {A : CxSh.{_,u} (EtSite X)} (hA : A.BoundedBelow) :
    Geom.BaseChange (cart sq) A := by
  have : IsIntegralHom g :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq inferInstance
  exact (push_bc sq A).derived (pushToR f hA) (pushToR g (hA.imp fun _ h y => h _))

lemma Rcounit [EtIntegralBC.{max 1 u}]
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f]
    (A : CxSh.{_,u} (EtSite X)) :
    ((map f).Rcounit A).IsPull :=
  counit f A.god

lemma outsideR [EtIntegralBC.{max 1 u}]
    (f : X ⟶ Y) [IsIntegralHom f] (A : CxSh.{_,u} (EtSite X))
    {y : Y.GeomPt} (hy : y.center ∉ Set.range f) (i : ℤ) :
    Subsingleton ((((map f).Rpush A).stalk y).E i) :=
  outside f A.god hy i

lemma counit_closed [EtIntegralBC.{u}]
    (f : X ⟶ Y) [IsClosedImmersion f]
    (A : CxSh.{_,u} (EtSite X)) :
    ((map f).counitCx A).IsPull :=
  counit f A

end EtIntegralBC

/-- Strictly local property for integral extension to a domain. -/
class StrictIntegral : Prop where
  domain {R B : Type} [CommRing R] [StrictHenselian R]
    [CommRing B] [IsDomain B] [Algebra R B] [Algebra.IsIntegral R B] :
    StrictHenselian B

end OAI.NumberTheory.Transcendence
