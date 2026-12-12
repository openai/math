module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Counterexample
public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Polynomial contact estimates

Polynomial equations of subpower degree and logarithmic coefficient norm
give a bound on the dimension of the tangent space along the approximants.
The diagonal relation rows specify the free exponential coordinates and
supply both multiplicative and additive equations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open MvPolynomial Filter
open scoped MvPolynomialNorm

def BoundedJacobianSystem.jacobian {σ ω R : Type*} [CommRing R]
    (f : ω → MvPolynomial σ ℤ) (x : σ → R) :
    Matrix ω σ R :=
  Matrix.of fun j k => aeval x (pderiv k (f j))

/-- Polynomial equations of subpower complexity with tangent dimension at most `h - 1`. -/
structure BoundedJacobianSystem {I : Type} (c : GrowthScale I) {n : ℕ} (h : ℕ) (b : I → Coord n → ℂ) where
  w : ℕ
  f : I → Fin w → MvPolynomial (Coord n) ℤ
  degree (j) : c.Sub (fun i => ((f i j).totalDegree : ℝ))
  size (j) : c.Sub (fun i => Real.log (1 + ‖f i j‖))
  vanish : ∀ᶠ i in c.U, ∀ j, aeval (b i) (f i j) = 0
  high : ∀ᶠ i in c.U,
    Fintype.card (Coord n) ≤ (BoundedJacobianSystem.jacobian (f i) (b i)).rank + (h-1)

/-- Relation rows. `J` indexes the free coordinates, its complement indexes the rows. -/
structure PolynomialContact.Rows {I : Type} (c : GrowthScale I) {n : ℕ}
    (b : I → Coord n → ℂ) (J : Finset (Fin n)) (r : I → ↥(Jᶜ) → Fin n → ℤ) : Prop where
  small (j k) : c.Sub (fun i => r i j k)
  pivot : ∀ᶠ i in c.U, ∀ j, r i j j ≠ 0
  diagonal : ∀ᶠ i in c.U, ∀ j k : ↥(Jᶜ), j ≠ k → r i j k = 0
  y : ∀ᶠ i in c.U, ∀ j, ∏ k, b i (.inl k) ^ r i j k = 1
  z : ∀ᶠ i in c.U, ∀ j, ∑ k, (r i j k : ℂ) * (b i (.inr k) - 1) = 0

def PolynomialContact : Prop :=
  ∀ {I : Type} (c : GrowthScale I) {p n : ℕ} [Fact p.Prime] (z : Fin n → ℂ_[p]),
    Counterexample p n z →
    ∀ (b : I → Coord n → ℂ),
    (∀ᶠ i in c.U, ∀ j, b i j ≠ 0) →
    (∀ P : MvPolynomial (Coord n) ℤ,
      ∀ᶠ i in c.U, aeval (b i) P = 0 ↔ aeval (exponentialCoordinates z) P = 0) →
    (∃ j, ∀ᶠ i in c.U, Transcendental ℚ (b i (.inl j))) →
    ∀ (J : Finset (Fin n)) r, PolynomialContact.Rows c b J r →
    Nonempty (BoundedJacobianSystem c J.card b)

end OAI.NumberTheory.Transcendence.PadicSchanuel
