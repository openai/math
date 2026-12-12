module

public import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
public import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-! # Numerical periods of mixed Tate motives and 1-motives -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Rationally independent complex logarithms of algebraic numbers. -/
theorem algebraicIndependent_logarithms.{u} :
    ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ :=
  Exponential.LogAI.assembled

/-- Joint algebraic independence of π and the logarithms of the primes. -/
theorem algebraicIndependent_pi_primeLogs :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) :=
  Exponential.PiAndPrimeLogs.assembled

end OAI.NumberTheory.Transcendence.MixedTate
