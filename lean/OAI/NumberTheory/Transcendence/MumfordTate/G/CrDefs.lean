module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Crystalline Frobenius operators

Given a family `φ : Phi` of automorphisms of ℂ (one per prime p and
embedding ι), we introduce `X.cr φ p ι`. In application, p-adic periods
of geometric objects will be crystalline for large p, and we take the
automorphisms extending period ring Frobenius. Then our matrices give the
crystalline Frobenius (over the finite residue field) on de Rham
coordinates.

Here also `X.TraceAgreement φ` for the Frobenius compatibility input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith.Local Groups Matrix Filter

variable {n : Type} [DecidableEq n] [Fintype n]

namespace MumfordTate

/-- A family of automorphisms, one for each p and each embedding. -/
abbrev Phi :=
  (p : Nat.Primes) → (qbar →+* PadicAlgCl p) → GalC

variable (φ : Phi) (K : IntermediateField ℚ ℂ) (p : Nat.Primes)
  (ι : qbar →+* PadicAlgCl p)

/-- Relative Frobenius automorphism. -/
def Phi.over : GalC := φ p ι ^ resDeg K ι

@[simp]
lemma Phi.over_bot : φ.over ⊥ p ι = φ p ι := by simp [over]

/-- Relative Frobenius fixes the base field, at large primes. -/
def Phi.Valid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, Fixes (φ.over K p ι) K

end MumfordTate

open MumfordTate

namespace Groups.RSys

variable {K : IntermediateField ℚ ℂ} (X : Sys K n) (φ : Phi)

/-- The crystalline operator in de Rham coordinates, via comparison. -/
def cr (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p) : GL n ℂ :=
  X.pp p ι * twist (φ.over K p ι) (X.pp p ι)⁻¹

/-- The same, in Betti coordinates. -/
def crBetti (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p) : GL n ℂ :=
  X.P⁻¹ * X.cr φ p ι * X.P

/-- Rational common characteristic polynomials in comparisons with a
system endomorphism C inserted. -/
def TraceAgreement : Prop :=
  ∀ C : Matrix n n ℂ, X.IsHom X C →
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, ∃ f : Polynomial ℚ,
      ((X.cr φ p ι).val * X.dR X C).charpoly = f.map (algebraMap ℚ ℂ) ∧
      ∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K ι σ →
        ((X.rho ℓ σ).val * C).charpoly = f.map (algebraMap ℚ ℂ)

/-- Purity at weight w, for crystalline Frobenius. -/
def CrPure (w : ℤ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ ι α, (X.cr φ p ι).val.charpoly.IsRoot α →
    ‖α‖ ^ 2 = (resCard K ι : ℝ) ^ w

/-- Bounded algebraic degree of eigenvalues of crystalline Frobenius. -/
def CrBoundedDeg : Prop :=
  ∃ D : ℕ, ∀ᶠ p : Nat.Primes in cofinite, ∀ ι α, (X.cr φ p ι).val.charpoly.IsRoot α →
    IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ D

/-- The expected integrality predicate in Hodge type (0,0). -/
def CrIntegral : Prop :=
  (∀ x, X.T (.hod x) = 1) →
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι (f : Polynomial ℚ),
      (X.cr φ p ι).val.charpoly = f.map (algebraMap ℚ ℂ) →
      ∀ j, ‖(f.coeff j : ℚ_[p])‖ ≤ 1

/-- Relative Frobenius automorphism fixes the crystalline operator. -/
def CrFixed : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ ι,
    twist (φ.over K p ι) (X.cr φ p ι) = X.cr φ p ι

/-- Tate Galois action. -/
def EtTate (t : Sys K Unit) : Prop :=
  ∀ ℓ σ, (t.rho ℓ σ).val () () = stdEmb ℓ (cycQ ℓ σ.val).val

/-- Tate crystalline Frobenius. -/
def CrTate (t : Sys K Unit) (φ : Phi) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ ι,
    (t.cr φ p ι).val () () = (resCard K ι : ℂ)⁻¹

end Groups.RSys
end OAI.NumberTheory.Transcendence
