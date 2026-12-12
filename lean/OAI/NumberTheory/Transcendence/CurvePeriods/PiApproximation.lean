module

public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

open Filter Polynomial Real

/-- The minimum of |P(π)| for nonzero integer polynomials of degree at most d
and coefficient norm at most H is H^(-d + o(1)). -/
theorem polynomial_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval π P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval π P| ≤ H ^ (-(d : ℝ) + ε) := by
  have he (P : ℤ[X]) : ‖aeval (π : ℂ) P‖ = |aeval π P| := by
    have h : aeval (π : ℂ) P = (aeval π P : ℝ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) π P
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have h := (Approx.pi_polynomial_approximation.poly d hd).minResult
  filter_upwards [h.asymptotic ε hε] with H hH
  obtain ⟨lo, P, ⟨hp, hdeg⟩, hn, hi⟩ := hH
  constructor
  · intro Q hQ hQd hQn
    rw [← he]
    exact lo Q ⟨hQ, hQd⟩ hQn
  · exact ⟨P, hp, hdeg, hn, (he P).symm.le.trans hi⟩

/-- The best simultaneous approximation to π, …, π^d with a common denominator
at most H has error H^(-1/d + o(1)) after multiplication by the denominator. -/
theorem simultaneous_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  have h := Approx.pi_polynomial_approximation.simultaneous d hd
  filter_upwards [h.minResult.asymptotic ε hε] with H hH
  obtain ⟨lo, q, hq, hqH, hi⟩ := hH
  constructor
  · intro r hr hrH p
    exact (lo r hr hrH).trans ((h.least r).2 (Set.mem_range_self p))
  · obtain ⟨p, hp⟩ := (h.least q).1
    exact ⟨q, p, hq, hqH, hp.le.trans hi⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
