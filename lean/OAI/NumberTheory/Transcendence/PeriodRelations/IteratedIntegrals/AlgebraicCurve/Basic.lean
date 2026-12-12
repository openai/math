module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Divisor
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Jacobian.Admissibility
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.FiberCover.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Further dictionary: curves

Addendum for Paper 5. See WAlg.

* Agreement of complex branched-cover multiplicities with algebraic
  orders; agreement of degrees with degrees of function-field
  extensions; agreement of full symmetric geometric monodromy in
  function-field and complex topological senses.
* The Jacobian, taken in the Albanese definition in WAdm, classifies
  divisor classes of degree zero.

All over the algebraic numbers, consistently with the main statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve

open Curve
open AlgebraicGeometry CategoryTheory

variable {X Y : Curve}

/-- Underlying point. -/
def base (x : X.P) : X.X.X := x.val.support

scoped instance (X : Curve) : IsLocallyNoetherian X.X.X :=
  LocallyOfFiniteType.isLocallyNoetherian X.X.π

/-- Order at an algebraic point (junk value on 0). -/
def order (x : X.P) (t : X.Fr) : ℤ :=
  Scheme.ord (X := X.X.X) t (base x)

/-- `ι` is the function-field embedding for `p`: commutativity
on generic points. -/
def Pull (p : X.X ⟶ Y.X) (ι : Y.Fr →+* X.Fr) : Prop :=
  p.hom.pt X.etaPt = Y.etaPt.map ι

/-- Local agreement. -/
structure LocalDictionary : Prop where
  bij (X : Curve) : Set.BijOn (fun x : X.P => base x) Set.univ {b | Order.coheight b = 1}
  closed (X : Curve) (b : X.X.X) : IsClosed ({b} : Set X.X.X) ↔ Order.coheight b = 1
  dvr {X : Curve} (x : X.P) : IsDiscreteValuationRing (X.X.X.presheaf.stalk (base x))
  parameter {X : Curve} (x : X.P) : ∃ t : X.Fr, t ≠ 0 ∧ order x t = 1
  ord {X : Curve} (x : X.P) (t : X.Fr) : order x t = divf t x
  pull {X Y : Curve} {p : X.X ⟶ Y.X} : Nonconstant p → ∃! ι, Pull p ι
  mult {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) {ι} (hi : Pull p ι)
      (x : X.P) (t : Y.Fr) :
    order x (ι t) = Curve.mult p.pt (X.atC x) * order (p.pt x) t
  weier {X : Curve} (hg : 2 ≤ X.genus) (hh : X.Hyper) (x : X.P) :
    X.mate x = x ↔ ∃ t : X.Fr, t ≠ 0 ∧ -(X.genus : ℤ) ≤ order x t ∧
      order x t < 0 ∧ ∀ y ≠ x, 0 ≤ order y t

open Classical in
/-- Fiber multiplicity: order of pullback of a local parameter;
off the fiber, zero. -/
def multiplicity (p : X.X ⟶ Y.X) (ι : Y.Fr →+* X.Fr) (y : Y.P) (t : Y.Fr)
    (x : X.P) : ℤ :=
  if p.pt x = y then order x (ι t) else 0

/-- Field degree. -/
def relativeDegree {K L : Type} [Field K] [Field L] (ι : K →+* L) : ℕ :=
  letI := ι.toAlgebra
  Module.finrank K L

/-- Absolute Galois action on embeddings gives the symmetric group. -/
def FullOver {K L : Type} [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ σ : Equiv.Perm (L →ₐ[K] AlgebraicClosure K),
    ∃ g : (AlgebraicClosure K) ≃ₐ[K] AlgebraicClosure K,
      ∀ e, g.toAlgHom.comp e = σ e

def Symmetric {K L : Type} [Field K] [Field L] (ι : K →+* L) : Prop :=
  letI := ι.toAlgebra
  FullOver (K := K) (L := L)

/-- Purely algebraic criterion for symmetric pole covers. -/
def AlgebraicCover (p : X.X ⟶ P1.curve.X) (x : X.P) (h : ℕ) : Prop :=
  3 ≤ h ∧ Nonconstant p ∧
  ∃ ι, Pull p ι ∧ relativeDegree ι = h ∧ Symmetric ι ∧
    ∀ t, order P1.ptInfty t = 1 →
    multiplicity p ι P1.ptInfty t = Finsupp.single x (h : ℤ)

/-- Cover agreement. -/
structure CoverDictionary : Prop where
  finite {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) {ι} (hi : Pull p ι) :
    letI := ι.toAlgebra
    FiniteDimensional Y.Fr X.Fr
  degree {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) {ι} (hi : Pull p ι) :
    relativeDegree ι = Curve.degree p.pt
  symmetric {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) {ι} (hi : Pull p ι) :
    Symmetric ι ↔ FiberCover.FullMonodromy (p.pt : X.C → Y.C)
  unramified {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) {ι} (hi : Pull p ι)
      {y : Y.P} {t : Y.Fr} (ht : order y t = 1) :
    FiberCover.Unramified p.pt (Y.atC y) ↔
      ∀ x : X.P, p.pt x = y → order x (ι t) = 1
  cover {X : Curve} (p : X.X ⟶ P1.curve.X) (x : X.P) (h : ℕ) :
    (∃ g : FiberCover X x h, g.f = p) ↔ AlgebraicCover p x h

/-- Weighted sum of Abel images. -/
def abel (J : Jacobian X) : X.Divs →+ J.A.ratPt :=
  Finsupp.liftAddHom fun x => (zmultiplesHom _ (J.A.run J.j x))

structure AbelDictionary : Prop where
  onto {X : Curve} (J : Jacobian X) (z : J.A.ratPt) :
    ∃ D : X.Divs, deg D = 0 ∧ abel J D = z
  exact {X : Curve} (J : Jacobian X) (D : X.Divs) :
    (deg D = 0 ∧ abel J D = 0) ↔
      ∃ t : X.Fr, t ≠ 0 ∧ divf t = D

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve
