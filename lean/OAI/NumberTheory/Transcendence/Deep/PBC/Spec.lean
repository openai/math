module

public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.KilledBy
public import OAI.NumberTheory.Transcendence.Deep.Et.Square
public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Statement: Étale proper base change -/

public section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
universe u

/-- Proper base change for bounded below complexes of torsion sheaves.
`u` is the coefficient universe. -/
class EtProperBaseChange : Prop where
  bc {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [IsProper f] (sq : IsPullback j g f i) {A : CxSh.{_,u} (EtSite X)}
    (hA : A.BoundedBelow) (ht : A.IsTorsion) :
    Geom.BaseChange (EtSite.cart sq) A
  compare {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [IsProper f] (sq : IsPullback j g f i) {y : Y} {y' : Y'}
    (hy : IsStrictCenter y) (hy' : IsStrictCenter y') (he : i y' = y)
    {A : CxSh.{_,u} (EtSite X)} (hA : A.BoundedBelow) (ht : A.IsTorsion) :
    (EtSite.map j).Compare A

end OAI.NumberTheory.Transcendence
