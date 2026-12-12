module

public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.KilledBy
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
public import Mathlib.AlgebraicGeometry.Normalization

/-! # Étale comparison dévissage statements

Input throughout: a morphism j from a cohomologically compact site T
to the étale site of a qcqs scheme X. We want to show that pullback
preserves cohomology with torsion coefficients.

* `EtCompareDevissage.of_point` reduces, for fixed torsion bound n,
  to skyscrapers with prime field coefficients.
* `EtCompareDevissage.of_norm` reduces to (derived) pushforward of
  constants along normalizations in finite extensions of residue fields.
* `EtCompareDevissage.of_killed` passes from all n to general torsion.
* `EtCompareChow.chow` reduces (for a family of questions of this type)
  to the projective line and closed immersion cases of base change.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

universe s t u v


namespace Geom

variable {S : Site.{s}} {T : Site.{t}}

def CompareKilled (j : Geom T S) (n : ℕ) : Prop :=
  ∀ ⦃A : CxSh.{_,u} S⦄, A.BoundedBelow → A.KilledBy n → j.Compare A

def CompareTorsion (j : Geom T S) : Prop :=
  ∀ ⦃A : CxSh.{_,u} S⦄, A.BoundedBelow → A.IsTorsion → j.Compare A

end Geom

/-- A test input: push ℤ/p along f. -/
abbrev EtSite.test {Z X : Scheme.{0}} (f : Z ⟶ X) (p : ℕ) : CxSh.{_,1} (EtSite X) :=
  (EtSite.map f).Rpush (.const _ (Cx.single 0 (ZMod p)))

abbrev residExtension {X : Scheme.{0}} (x : X) (K : Type) [Field K]
    [Algebra (X.residueField x) K] : Sp K ⟶ X :=
  Sp.map (algebraMap (X.residueField x) K) ≫ X.fromSpecResidueField x


/-- Universe levels: `u` coefficients in output, `v` site T. -/
class EtCompareDevissage : Prop where
  of_point {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
      {T : Site.{v}} (j : Geom T (EtSite X))
      (hc : CohCompactSite.{v, max 1 u, max 1 u} T)
      {n : ℕ} (hn : 0 < n)
      (test : ∀ (x : X.GeomPt) (p : ℕ), p.Prime → p ∣ n →
        j.Compare (EtSite.test x.hom p)) :
    Geom.CompareKilled.{_,_,u} j n

  of_norm {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
      {T : Site.{v}} (j : Geom T (EtSite X))
      (hc : CohCompactSite.{v, max 1 u, max 1 u} T)
      {n : ℕ} (hn : 0 < n)
      (test : ∀ (x : X) (K : Type) [Field K] [Algebra (X.residueField x) K]
        [FiniteDimensional (X.residueField x) K] (p : ℕ), p.Prime → p ∣ n →
        j.Compare (EtSite.test (residExtension x K).fromNormalization p)) :
    Geom.CompareKilled.{_,_,u} j n

  of_killed {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
      {T : Site.{v}} (j : Geom T (EtSite X))
      (hc : CohCompactSite.{v, 0, u} T)
      (hall : ∀ n : ℕ, 0 < n → Geom.CompareKilled.{_,_,u} j n) :
    Geom.CompareTorsion.{_,_,u} j


/-- A scheme morphism and two comparison settings fit into a commutative
square with BC for n-torsion, all complexes bounded below. -/
def CompareEdge {X Y : Scheme.{0}} {T T' : Site.{v}} (n : ℕ) (g : Y ⟶ X)
    (i : Geom T (EtSite X)) (j : Geom T' (EtSite Y)) : Prop :=
  ∃ (g' : Geom T' T) (sq : i.comp g' = (EtSite.map g).comp j),
    ∀ ⦃A : CxSh.{_,u} (EtSite Y)⦄, A.BoundedBelow → A.KilledBy n → Geom.BaseChange sq A

/-- Chow reduction. Universe levels: `u` coefficients in output, `v` sites. -/
class EtCompareChow : Prop where
  chow {S : Scheme.{0}} [IsAffine S] {n : ℕ} (hn : 0 < n)
      (T : ∀ {X} (f : X ⟶ S) [IsProper f], Site.{v})
      (j : ∀ {X} (f : X ⟶ S) [IsProper f], Geom (T f) (EtSite X))
      (hc : ∀ {X} (f : X ⟶ S) [IsProper f], CohCompactSite.{v, max 1 u, max 1 u} (T f))
      (base : Geom.CompareKilled.{_,_,max 1 u} (j (𝟙 S)) n)
      (closed : ∀ {X Y : Scheme} (g : Y ⟶ X) [IsClosedImmersion g] (f : X ⟶ S) [IsProper f],
        CompareEdge.{max 1 u} n g (j f) (j (g ≫ f)))
      (line : ∀ {X : Scheme} (f : X ⟶ S) [IsProper f],
        CompareEdge.{max 1 u} n (ProjectiveLine.π X) (j f) (j (ProjectiveLine.π X ≫ f)))
      {X : Scheme} (f : X ⟶ S) [IsProper f] :
    Geom.CompareKilled.{_,_,u} (j f) n

end OAI.NumberTheory.Transcendence
