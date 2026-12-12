module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GenericPeriods
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Quotients

/-!
# Assignment of endpoints

This file describes how to use the opening data `O`.
Take any smooth affine families over opens in the algebraic line.
For each there is a nonempty open of assigned endpoints.
Near any assigned endpoint we have the guaranteed geometry
(after restricting to a Zariski neighborhood): a good pair,
a de Rham frame, period matrices. If the endpoint is `1`,
an appropriate reading is in `O.packs`. Conversely the `O.packs`
are exactly such marked readings and their combinations.

We work over qbar; as an addendum we give compatibility with
models over subfields.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Polynomial AlgebraicGeometry CategoryTheory Module Matrix

variable {K : Type} [Field K]

abbrev Loc (D : K[X]) := Localization.Away D
abbrev coord (D : K[X]) : Loc D := algebraMap K[X] _ X

/-- Smooth affine family on a nonempty open of the line. -/
structure Family (K : Type) [Field K] (d : ℕ) where
  D : K[X]
  nonzero : D ≠ 0
  space : SchFT (Loc D)
  affine : IsAffine space.X
  sm : SmoothOfRelativeDimension d space.π

variable {d : ℕ} {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

abbrev Comparison (K n : Type) [Field K] [DecidableEq n] [Fintype n] :=
  (K →+* ℂ) → ℂ → GL n ℂ

namespace Family
variable (F : Family K d)

abbrev R := Loc F.D

abbrev u : F.R := coord F.D
abbrev Here (t : K) := F.D.eval t ≠ 0
abbrev Good := HasGoodPair F.space

abbrev cell := Cell.single F.space
abbrev DR := F.cell.HN d
abbrev Frame (n : Type) := Basis n F.R F.DR

/-- Restrict over a ring map. -/
abbrev spN {A : Type} [CommRing A] {ρ : F.R →+* A}
    {Y : SchFT A} (c : SFT.Cart (Sp.map ρ) Y F.space) :
    F.DR →ₛₗ[ρ] (Cell.single Y).HN d :=
  (Cell.Along.singleCart c).pullN d

/-- Specialize to a fiber. -/
def spD {k : Type} [Field k] {ρ : F.R →+* k}
    {Y : SchFT k} (c : SFT.Cart (Sp.map ρ) Y F.space) (x : F.DR) :
    (Cell.single Y).HD d :=
  (Cell.single Y).fromN d (F.spN c x)

/-- Pointwise period matrices in the chosen de Rham frame,
using *some* (rational) Betti bases for each point. We include
fibers taken over fields k embedding in ℂ. -/
def Reading (e : F.Frame n) (P : Comparison K n) : Prop :=
  ∀ (k : Type) [Field k] (ρ : F.R →+* k)
    (Y : SchFT k) (c : SFT.Cart (Sp.map ρ) Y F.space) (s : k →+* ℂ),
    ∃ r : (Cell.single Y).Frames s d n,
      (∀ i, F.spD c (e i) = r.d i) ∧
      (P ((s.comp ρ).comp (algebraMap K _)) (s (ρ F.u))).val =
        (2 * Real.pi * Complex.I)^d • r.period.val

/-- A base where we can take frames. -/
structure Framed : Prop where
  frame : ∃ (n : Type) (_ : Fintype n), Nonempty (F.Frame n)
  universal {A : Type} [CommRing A] {ρ : F.R →+* A}
    {Y : SchFT A} (c : SFT.Cart (Sp.map ρ) Y F.space) :
    IsBC ρ (F.spN c)
  reading {n : Type} [DecidableEq n] [Fintype n] (e : F.Frame n) :
    ∃ P, F.Reading e P

/-- G restricts F (on the same parameter). -/
def Restricts (G F : Family K d) : Prop :=
  ∃ r : F.R →+* G.R, r F.u = G.u ∧
    (∀ a, r (algebraMap K F.R a) = algebraMap K G.R a) ∧
    Nonempty (SFT.Cart (Sp.map r) G.space F.space)

/-- Constant family. -/
def Constant : Prop :=
  ∃ Y : SchFT K, Nonempty (SFT.Cart (Sp.map (algebraMap K F.R)) F.space Y)

section Qbar

/-- A marked reading: good with frame, endpoint 1, comparison admitted by O. -/
structure Marked (F : Family qbar d) (O : Openings)
    (e : F.Frame n) (P : Pack n) : Prop where
  good : F.Good
  here : F.Here 1
  reading : F.Reading e P
  pack : O.packs P

/-- Assignment of endpoints: done once, independently of primes. -/
def Assigned (F : Family qbar d) (O : Openings) (t : qbar) : Prop :=
  ∃ G : Family qbar d, G.Restricts F ∧ G.Good ∧ G.Here t ∧
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (e : G.Frame n) (P : Pack n),
      G.Reading e P ∧ O.packs (P.focus t 1)

end Qbar

end Family

/-- Geometric objects to use for horizontal generators (on endpoint opens). -/
inductive Object (O : Openings) : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n], Pack n → Prop where
| family {d : ℕ} (F : Family qbar d)
    {n : Type} [DecidableEq n] [Fintype n] (e : F.Frame n) (P : Pack n) :
    F.Marked O e P → Object O P
| sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} :
    Object O P → Object O Q → Object O (P.sum Q)
| tensor {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} :
    Object O P → Object O Q → Object O (P.kronecker Q)
| dual {n : Type} [DecidableEq n] [Fintype n] {P : Pack n} :
    Object O P → Object O P.dual

/-- Compatibility with models over smaller fields k, for polygon.

If F is defined over k and allowed after base change, at the
endpoint 1, then

* it has a framed neighborhood over k;
* taking frames on any neighborhood, any reading qualifies (two
  quotient conditions sufficing for the polygon theorem).
-/
structure Compatible (K : Type) [Field K] (i : K →+* qbar)
    (O : Openings) (F : Family K d) : Prop where
  neighborhood : ∃ G : Family K d, G.Restricts F ∧ G.Here 1 ∧ G.Framed

  allowed (G : Family K d) : G.Restricts F → G.Here 1 →
    ∀ {n : Type} [DecidableEq n] [Fintype n] (e : G.Frame n) (M : Comparison K n),
    G.Reading e M →
    ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m) (P : Pack m),
      O.packs P ∧
      let Q : Pack n := fun σ => M (σ.comp i)
      Q.QuotientOf P ∧ Q.dual.QuotientOf P.dual

structure Correct (O : Openings) : Prop where
  here {d : ℕ} (F : Family qbar d) (t : qbar) :
    F.Assigned O t → F.Here t
  /-- A nonempty Zariski open. -/
  opens {d : ℕ} (F : Family qbar d) :
    ∃ D : qbar[X], D ≠ 0 ∧ (∃ t, F.Assigned O t) ∧
      ∀ t, F.Assigned O t ↔ D.eval t ≠ 0
  constant {d : ℕ} (F : Family qbar d) (t : qbar) :
    F.Constant → F.Here t → F.Assigned O t
  /-- Compatibility with affine changes of parameter, conjugation,
  and open restriction (also with isomorphism of families). -/
  transport {d : ℕ} (F G : Family qbar d)
      (τ : qbar →+* qbar) (t t' a : qbar) (r : F.R →+* G.R)
      (c : SFT.Cart (Sp.map r) G.space F.space) :
    (∀ x, r (algebraMap qbar _ x) = algebraMap qbar _ (τ x)) →
    r F.u = algebraMap qbar _ (τ t) + algebraMap qbar _ a * (G.u - algebraMap qbar _ t') →
    a ≠ 0 → G.Here t' → (F.Assigned O t ↔ G.Assigned O t')

  endpoint {d : ℕ} (F : Family qbar d) :
    F.Assigned O 1 ↔
      ∃ G : Family qbar d, G.Restricts F ∧
        ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n)
          (e : G.Frame n) (P : Pack n), G.Marked O e P
  assigned {d : ℕ} (F : Family qbar d)
      {n : Type} [DecidableEq n] [Fintype n] (e : F.Frame n) (P : Pack n) :
    F.Marked O e P → F.Assigned O 1
  objects {n : Type} [DecidableEq n] [Fintype n] (P : Pack n) :
    Object O P ↔ O.packs P
  compatible {d : ℕ} (K : Type) [Field K] (i : K →+* qbar) (F : Family K d)
      (X' : Family qbar d) (r : F.R →+* X'.R)
      (c : SFT.Cart (Sp.map r) X'.space F.space) :
    (∀ x, r (algebraMap K _ x) = algebraMap qbar _ (i x)) →
    r F.u = X'.u →
    X'.Assigned O 1 → Compatible K i O F

/-- Routine calibration for our convention of presenting opens by
polynomial localization. -/
structure OnLine (K : Type) [Field K] : Prop where
  presentations {S : Scheme.{0}} (ι : S ⟶ Sp K[X]) (hne : Nonempty S)
      (op : IsOpenImmersion ι) :
    ∃ (D : K[X]) (_ : D ≠ 0) (e : Sp (Loc D) ≅ S),
      e.hom ≫ ι = Sp.map (algebraMap K[X] (Loc D))
  families (D : K[X]) (d : ℕ) {Y : Scheme.{0}} (π : Y ⟶ Sp (Loc D))
      (sm : SmoothOfRelativeDimension d π) :
    IsAffineHom π ↔ IsAffine Y ∧ IsSFT π
  points (D : K[X]) (A : Type) [CommRing A] (i : K →+* A) (x : A) :
    (IsUnit (D.eval₂ i x) ↔ ∃ r : Loc D →+* A,
      r.comp (algebraMap K _) = i ∧ r (coord D) = x)
  point_ext (D : K[X]) {A : Type} [CommRing A] (r s : Loc D →+* A) :
    r.comp (algebraMap K _) = s.comp (algebraMap K _) → r (coord D) = s (coord D) → r = s
  inclusion (D : K[X]) (h : D ≠ 0) :
    IsOpenImmersion (Sp.map (algebraMap K[X] (Loc D))) ∧ Nonempty (Sp (Loc D))
  restriction {D E : K[X]} (r : Loc D →+* Loc E)
      (ru : r (coord D) = coord E)
      (rc : r.comp (algebraMap K _) = algebraMap K _) :
    IsOpenImmersion (Sp.map r)

  /-- Pullback of the scheme by substitution. -/
  pullback {k : Type} [Field k] (D : K[X]) (φ : K[X] →+* k[X]) :
    ∃ r : Loc D →+* Loc (φ D),
      r.comp (algebraMap K[X] _) = (algebraMap k[X] _).comp φ ∧
        IsPullback (Sp.map r) (Sp.map (algebraMap k[X] _))
          (Sp.map (algebraMap K[X] _)) (Sp.map φ)
  change {k : Type} [Field k] {d : ℕ}
      (F : Family K d) (D' : k[X]) (h : D' ≠ 0) (r : F.R →+* Loc D') :
    ∃ Y : SchFT (Loc D'), Nonempty (SFT.Cart (Sp.map r) Y F.space) ∧
      IsAffine Y.X ∧ SmoothOfRelativeDimension d Y.π
  substitution {k : Type} [Field k]
      (D : K[X]) (h : D ≠ 0) (i : K →+* k) (a b : k) (ha : a ≠ 0) :
    let φ := Polynomial.eval₂RingHom ((Polynomial.C).comp i)
      (C a * Polynomial.X + C b)
    φ D ≠ 0 ∧ ∀ t, (φ D).eval t = D.eval₂ i (a * t + b)
  common (D E : K[X]) :
    ∃ r : Loc D →+* Loc (D * E),
      r.comp (algebraMap K _) = algebraMap K _ ∧ r (coord D) = coord (D * E)
  /-- One may always restrict the base (same parameter), transporting
  frames and readings verbatim. -/
  restrict {d : ℕ} (F G : Family K d) (r : F.R →+* G.R)
      (c : SFT.Cart (Sp.map r) G.space F.space)
      (ru : r F.u = G.u)
      (rc : r.comp (algebraMap K _) = algebraMap K _) :
    (F.Good → G.Good) ∧
      ∀ {n : Type} [DecidableEq n] [Fintype n] (e : F.Frame n),
      ∃ e' : G.Frame n, (∀ i, e' i = F.spN c (e i)) ∧
        ∀ P, F.Reading e P → G.Reading e' P

structure Assignment : Prop where
  correct (O : Openings) : O.Valid → Correct O
  line (K : Type) [Field K] : OnLine K

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
