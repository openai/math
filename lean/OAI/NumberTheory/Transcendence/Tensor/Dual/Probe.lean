module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic probe interface

In the arithmetic trace arguments of the target papers one obtains a congruence
modulo a power of two with small real error, violating a robust Euclidean tensor
price bound. We use a dual formulation.

The price bound and real lattice transference will produce a `Probe`: a small
integral linear functional on a tensor power, nonzero on the target power
but annihilating every sufficiently cheaply prepared, symmetric atom
of algebraic-integer coefficients and bounded house. Passing to the
zero locus of the corresponding polynomial equations allows arbitrary
cost-bounded families obtained by polynomial parametrization. Instead of
tracing a tensor, we can propagate the exact vanishing of the probe by
the product formula.

Here we record only the functional and elementary interface. Exponents
for size bounds are in bits per copy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

/-- Integral separator. The atom test `cheap` will typically be a TP upper bound. -/
structure Probe (I : Type) [Fintype I]
    (target : I → ℤ) (cheap : ∀ n : ℕ, ((Fin n → I) → ℂ) → Prop) (B H : ℝ) where
  /-- Number of copies. -/
  n : ℕ
  pos : 0 < n
  /-- Coefficients of the linear functional. No symmetry required. -/
  f : (Fin n → I) → ℤ
  small (w : Fin n → I) : |(f w : ℝ)| ≤ (2 : ℝ) ^ (H * n)
  nonzero : f ⬝ᵥ (fun w => ∏ k, target (w k)) ≠ 0
  annihilate (x : (Fin n → I) → qbar)
      (sym : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), x (w ∘ σ) = x w)
      (integral : ∀ w, IsIntegral ℤ (x w))
      (house : ∀ (σ : qbar →+* ℂ) w, ‖σ (x w)‖ ≤ (2 : ℝ) ^ (B * n))
      (cheaply : ∀ (σ : qbar →+* ℂ), cheap n (σ ∘ x)) :
    (fun w => (f w : qbar)) ⬝ᵥ x = 0

end OAI.NumberTheory.Transcendence.Tensor.Dual
