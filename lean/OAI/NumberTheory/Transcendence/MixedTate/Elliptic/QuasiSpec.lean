module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodSpec
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Non-CM elliptic periods and quasi-periods

History paragraph, Paper 2 introduction.

The periods are for a tangent normalization over the algebraic numbers;
equivalently for nonzero regular differentials over the algebraic numbers.
Full Weierstrass periods, not half periods. Quasi-period via primitive
of `−℘` on the plane minus lattice.
-/

@[expose] public section

open AlgebraicGeometry Matrix UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

local notation "Pair" => _root_.PeriodPair

/-- An ordered basis of full periods, expressed via an algebraic tangent. -/
structure FullPeriods {k : Type} [Field k] {A : AGp (Sp k)} (s : (Sp k).pt ℂ)
    (v : A.ratLie) (L : Pair) : Prop where
  ne : v ≠ 0
  periods (z : ℂ) : z • A.extend s v ∈ A.lattice s ↔ z ∈ L.lattice

/-- A primitive of −℘ off the lattice; the value on the lattice is ignored. -/
def PrimitiveWP (L : Pair) (Z : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ∉ L.lattice → HasDerivAt Z (-L.weierstrassP z) z

/-- The two quasi-periods: additive shifts of any primitive. -/
def Quasis (L : Pair) (η : Fin 2 → ℂ) : Prop :=
  ∀ Z, PrimitiveWP L Z → ∀ z, z ∉ L.lattice →
    Z (z + L.ω₁) = Z z + η 0 ∧ Z (z + L.ω₂) = Z z + η 1


noncomputable def quasiTable (L : Pair) (η : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![L.ω₁, L.ω₂; η 0, η 1]

/-- Conventions and existence. -/
class QuasiTheory : Prop where
  periods {A} : EllipticCurve A → ∀ v : A.ratLie, v ≠ 0 → ∃ L, FullPeriods fiber v L
  primitive (L) : ∃ Z, PrimitiveWP L Z
  quasis (L) : ∃! η, Quasis L η
  legendre {L η} : Quasis L η →
    (quasiTable L η).det =
      if 0 < (L.ω₂ / L.ω₁).im then -tatePeriod else tatePeriod
  algebraic {A} : EllipticCurve A → ∀ {v : A.ratLie} {L}, FullPeriods fiber v L →
    L.g₂ ∈ qbar ∧ L.g₃ ∈ qbar
  comparison {A} : EllipticCurve A →
    ∀ {v : A.ratLie} {L η}, FullPeriods fiber v L → Quasis L η →
    ∃ (f : A.Frame (Fin 2)) (X : HSys (Fin 2)), f.mark.Integral ∧
      (∀ i, f.mark.real (Pi.single i 1) = quasiTable L η 0 i • A.extend fiber v) ∧
      f.Model X ∧ X.P.val = quasiTable L η
  curve {L : Pair} : L.g₂ ∈ qbar → L.g₃ ∈ qbar →
    ∃ A, EllipticCurve A ∧ ∃ v : A.ratLie, FullPeriods fiber v L

/-- Non-CM assertions in the history paragraph (P2). -/
structure QuasiTheorem : Prop where
  mt {A} : EllipticCurve A → NonCM A →
    ∀ X : HSys (Fin 2), A.Realizes X → X.mt id = ⊤
  transcendence {A} : EllipticCurve A → NonCM A →
    ∀ {v : A.ratLie} {L η}, FullPeriods fiber v L → Quasis L η →
    let periods := fun i : Fin 2 × Fin 2 => quasiTable L η i.1 i.2
    AlgebraicIndependent qbar periods ∧
    Algebra.trdeg qbar (IntermediateField.adjoin qbar (Set.range periods)) = 4

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
