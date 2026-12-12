module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Theta

/-!
# Supplement to the scalar theta formulas
-/

@[expose] public section
noncomputable section

open scoped UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-- *Arithmetic estimates* §F9, also supporting *p-adic Schanuel* theta formulas -/
class JacobiProductLaws : Prop extends Jacobi where
  eta_prod (τ : ℍ) : HasProd (fun n : ℕ => 1 - e τ ^ (n+1))
    (ModularForm.eta τ / e (τ/24))
  exp_ne (z) : e z ≠ 0
  exp_small {h : ℝ} (hh : 0 < h) (τ : ℍ) : ‖e (τ/h)‖ < 1
  theta_pair (τ z u) : HasSum (fun i : ℤ × ℤ => thetaTerm τ z i.1 * thetaTerm τ u i.2)
    (theta τ z * theta τ u)
  even_pair (τ z u j k) : HasSum (fun i : ℤ × ℤ => evenTerm τ z j i.1 * evenTerm τ u k i.2)
    (even τ z j * even τ u k)
  Z_bij (τ) : Function.Bijective (Z τ)
  Z_combo (τ v w σ) : Z τ (v + sign σ • w) = Z τ v + sign σ * Z τ w
  raw_phase (τ v w σ) :
    e (bracket v (sign σ • w)) *
      e ((v + sign σ • w) true * Z τ (v + sign σ • w)) =
    e (2 * sign σ * w true * Z τ v + w true * Z τ w) *
      e (v true * Z τ v / 2) ^ 2

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
