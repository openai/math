module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Basic

/-!
# Horizontal generators — geometric inputs

We specify an open on which a family has been presented *in a frame*.
Allowance of endpoints is also given in terms of framed presentations.
Once allowed, we admit all affine changes of parameter and conjugations
also, using transported open and frame. Thus for a given family one can
take the **union** of such opens (an endpoint in the union has at least
one such presentation at that endpoint).

Taking sums, tensors and duals always uses the furnished bases. In testing
a horizontal generator, write in *those frames*. This is harmless — the
condition on coordinates is unchanged on replacing with any rational
frame regular invertible at the endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open AlgebraicGeometry Matrix Filter Polynomial CategoryTheory

variable {n : Type} [DecidableEq n] [Fintype n]

abbrev Base (D : Polynomial qbar) := Localization.Away D

/-- The complex fiber reading. The pack (on the opened base) compares Betti
to de Rham: **some** Betti basis, and the basis furnished by the global
sections, with Tate twist. -/
def Reads (D : Polynomial qbar) (X : Cell (SchFT (Base D))) (d : ℕ)
    (e : n → X.HN d) (P : Pack n) : Prop :=
  ∀ ρ : Base D →+* ℂ,
    let φ := ρ.comp (algebraMap (Polynomial qbar) (Base D))
    let Xc := X.bch (Sp.map ρ)
    ∃ r : Xc.Frames (RingHom.id _) d n,
      (∀ j, Xc.fromN d ((X.bc _).pullN d (e j)) = r.d j) ∧
      (P (φ.comp C) (φ Polynomial.X)).val =
        (2 * Real.pi * Complex.I)^d • r.period.val

def HasGoodPair {A : Type} [CommRing A] (X : SchFT A) : Prop :=
  ∃ (Y : SchFT A) (j : X ⟶ Y) (m : ℕ) (B : Fin m → Y.X.IdealSheafData),
    IsProjective Y.π ∧ Y.π.SNC B ∧ IsOpenImmersion j.hom ∧
    (∀ y, y ∈ Set.range j.hom ↔ ∀ i, y ∉ (B i).support)

/-- A framed presentation from `H^d(d)` of a smooth affine family of
pure relative dimension d on D ≠ 0. We work on bases with good
compactification. -/
def Presented (D : Polynomial qbar) (P : Pack n) : Prop :=
  D ≠ 0 ∧ ∃ (X : SchFT (Base D)) (d : ℕ)
      (e : Module.Basis n (Base D) ((Cell.single X).HN d)),
    IsAffine X.X ∧ SmoothOfRelativeDimension d X.π ∧
    HasGoodPair X ∧ Reads D _ d e P

/-- Endpoint choices for each framed presentation. -/
structure Openings where
  allow : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n],
    Polynomial qbar → Pack n → Set qbar

instance : Inhabited Openings := ⟨⟨@fun _ _ _ _ _ => ∅⟩⟩

/-- Focus an affine parameter at t, scale a (so 1 now corresponds to t). -/
def Pack.focus (P : Pack n) (t a : qbar) : Pack n :=
  fun σ z => P σ (σ t + σ a * (z - 1))

namespace Openings

variable (O : Openings)

def Valid : Prop :=
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    (D : Polynomial qbar) (P : Pack n), Presented D P →
      (∀ t ∈ O.allow D P, D.eval t ≠ 0) ∧
      O.allow D P ∈ (cofinite : Filter qbar) ∧
      ((∀ σ z, P σ z = P σ 0) → ∀ t, D.eval t ≠ 0 → t ∈ O.allow D P)

/-- The objects allowed as inputs of horizontal generators. -/
inductive packs : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n], Pack n → Prop where
| focused {n : Type} [DecidableEq n] [Fintype n]
    (D : Polynomial qbar) (P : Pack n) (t a : qbar) :
    Presented D P → t ∈ O.allow D P → a ≠ 0 → packs (P.focus t a)
| one : packs (1 : Pack Unit)
| sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} : packs P → packs Q → packs (P.sum Q)
| kronecker {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} : packs P → packs Q → packs (P.kronecker Q)
| dual {n : Type} [DecidableEq n] [Fintype n] {P : Pack n} : packs P → packs P.dual
| twist {n : Type} [DecidableEq n] [Fintype n] {P : Pack n} :
    packs P → ∀ τ : qbar →+* qbar, packs (P.twist τ)

end Openings
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
