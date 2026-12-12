module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp

/-!
# Geometry of the measuring line (§M)

Here is the algebro-geometric base we use for measurements. It carries two
affine charts related by inversion; the base need not *definitionally* be
projective space. Only the charts are used to read off the geometry.

There is a distinguished measuring point, the origin in the first chart.
It and the point at infinity are always among the logarithmic punctures.

* `MeasuringChart`: one of the charts.
* `LineGeometry`: base with charts, locus of punctures.
* `NcfLine`: diagram of projective strict-normal-crossings degenerations
  over it. In the application we measure using the relative cohomology
  coming from such a diagram.

All can be taken over `ℚ`; to also work with integral models we allow a
general coefficient ring.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {R : Type} [CommRing R] {S : Scheme.{0}}

/-- The affine chart in a measuring line. -/
structure MeasuringChart (s : S ⟶ Sp R) (D : S.IdealSheafData) where
  inc : Sp R[X] ⟶ S
  d : R[X]
  over : inc ≫ s = Sp.map C
  openImm : IsOpenImmersion inc
  divisor : D.comap inc = Sp.ideal (Ideal.span {d})
  coeff_zero : d.coeff 0 = 0
  coeff_one : d.coeff 1 = 1
  sep : d.Separable
  leading : IsUnit d.leadingCoeff

attribute [instance] MeasuringChart.openImm

lemma MeasuringChart.ne_zero [Nontrivial R] {s : S ⟶ Sp R} {D : S.IdealSheafData}
    (c : MeasuringChart s D) : c.d ≠ 0 := by
  intro h
  have := c.coeff_one
  simp [h] at this

/-- A projective curve carrying the coordinate charts we use in measurement.
We don't ask that the two charts cover. -/
structure LineGeometry (R : Type) [CommRing R] where
  S : Scheme.{0}
  s : S ⟶ Sp R
  D : S.IdealSheafData
  aff : MeasuringChart s D
  inv : MeasuringChart s D
  projective : IsProjective s
  base : NcfBase s D
  transition {A : Type} [CommRing A] (f : R →+* A) (t : Aˣ) :
    Sp.map (eval₂RingHom f t) ≫ aff.inc =
    Sp.map (eval₂RingHom f ↑(t⁻¹)) ≫ inv.inc

attribute [instance] LineGeometry.projective

abbrev LineGeometry.d (L : LineGeometry R) : R[X] := L.aff.d

/-- Interface with the theory of finite covers. The denominator polynomial is
definitionally `L.d` = `L.aff.d`. -/
abbrev LineGeometry.line {k : Type} [Field k] (L : LineGeometry k) : Curves.Line k where
  d := L.d
  ne := L.aff.ne_zero

/-- Diagram for a measurement. We leave two indices as parameters (rather than
fields): the diagram shape and the index type for vertical labels (`V`). -/
structure NcfLine (J ι : Type) [SmallCategory J] [Fintype ι]
    (R : Type) [CommRing R] extends LineGeometry R where
  F : J ⥤ SFT S
  m : ι → ℕ
  V : ∀ j, ι → (F.obj j).X.IdealSheafData
  ncf : NcfDiagram s D m F V

variable {R' : Type} [CommRing R']

/-- Base-change data for measuring charts. -/
structure MeasuringChart.Cast {S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R'}
    {D : S.IdealSheafData} {D' : S'.IdealSheafData}
    (f : R →+* R') (h : S' ⟶ S) (c' : MeasuringChart s' D') (c : MeasuringChart s D) :
    Prop where
  d_map : c.d.map f = c'.d
  over : Sp.map (Polynomial.mapRingHom f) ≫ c.inc = c'.inc ≫ h

/-- Agreement of two bases through base change `R → R'`. -/
structure LineGeometry.Cart (f : R →+* R') (L' : LineGeometry R') (L : LineGeometry R) where
  hom : L'.S ⟶ L.S
  pb : IsPullback hom L'.s L.s (Sp.map f)
  comap : L.D.comap hom = L'.D
  aff : MeasuringChart.Cast f hom L'.aff L.aff
  inv : MeasuringChart.Cast f hom L'.inv L.inv

variable {J ι : Type} [SmallCategory J] [Fintype ι]

/-- Agreement of two measurement diagrams through base change `R → R'`. -/
structure NcfLine.Cart (f : R →+* R') (C' : NcfLine J ι R') (C : NcfLine J ι R)
    extends LineGeometry.Cart f C'.toLineGeometry C.toLineGeometry where
  cart : SFT.CartNat hom C'.F C.F
  m_eq : C.m = C'.m
  comapV (j : J) (i : ι) : (C.V j i).comap (cart.app j).hom = C'.V j i

end OAI.NumberTheory.Transcendence.MumfordTate.M
