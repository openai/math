module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ExponentialCoordinates
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Transverse counterexamples to p-adic Schanuel

We record the algebraic and tangent conditions of the tuples obtained by the
rank reduction. The contradiction argument rules out such tuples that stay
counterexamples under scaling by every nonnegative power of `p`.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open NormedSpace PadicComplex MvPolynomial

section
variable {n : ℕ} {F : Type*} [Field F]

/-- Tangency to the algebraic locus over the rationals, using integer equations. -/
def IsTangent (x v : Coord n → F) : Prop :=
  ∀ P : MvPolynomial (Coord n) ℤ, aeval x P = 0 →
    ∑ i, aeval x (pderiv i P) * v i = 0

/-- `dlog y - dz` on tangents. -/
def delta (x v : Coord n → F) (i : Fin n) : F :=
  v (.inl i) / x (.inl i) - v (.inr i)

/-- Transversality at a point of a field:
injectivity of `delta` on tangents; moreover,
for any derivation moving some `y`, and `H := ker r` defined over the constants with
`delta (Dx)` in `H`, not all of `H` is hit by `delta` on tangents. -/
structure Transverse [CharZero F] (x : Coord n → F) : Prop where
  inj : ∀ v, IsTangent x v → delta x v = 0 → v = 0
  miss (D : Derivation ℚ F F) (h : ∃ i, D (x (.inl i)) ≠ 0)
    {J : Type} [Fintype J] (r : J → Fin n → F) (hr : ∀ j i, D (r j i) = 0)
    (hd : ∀ j, ∑ i, r j i * delta x (D ∘ x) i = 0) :
    ∃ w : Fin n → F, (∀ j, ∑ i, r j i * w i = 0) ∧
      ∀ v, IsTangent x v → delta x v ≠ w

end

/-- Tuple with desired properties for the proof by contradiction.
Notably we have `Transverse` for any tuple with the same relations over ℤ. -/
structure Counterexample (p n : ℕ) [Fact p.Prime] (z : Fin n → ℂ_[p]) : Prop where
  small : ∀ i, ‖z i‖ < expRadius p
  norm_point : ∀ i, ‖exponentialCoordinates z i‖ = 1
  alg : ∀ i, IsAlgebraic ℚ_[p] (z i)
  alg_exp : ∀ i, IsAlgebraic ℚ_[p] (exp (z i))
  varies : ∃ i, Transcendental ℚ (exp (z i))
  transverse {F : Type} [Field F] [CharZero F] (x : Coord n → F)
    (hx : ∀ P : MvPolynomial (Coord n) ℤ, aeval x P = 0 ↔ aeval (exponentialCoordinates z) P = 0) :
    Transverse x

/-- Refuting such candidates; we can assume stable under scaling by powers of p. -/
def NoScaledCounterexample : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (z : Fin n → ℂ_[p]),
    (∀ j : ℕ, Counterexample p n (fun i => (p : ℂ_[p]) ^ j * z i)) → False

end OAI.NumberTheory.Transcendence.PadicSchanuel
