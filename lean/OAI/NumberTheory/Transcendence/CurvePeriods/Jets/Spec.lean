module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Key
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump

/-!
# Jet estimate interface

Paper 6. Version of lem:jets for use in booster. After pumping (the
jet substitution), test coefficients for which the weighted degree of
the displacement variable (lane `k`) is at most `δ` times block mass.
We assert that some such coefficient is not too small.

Here only ordinary integer coefficients are needed. There is no
restriction on degrees outside the pumped block.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

class JetEstimate : Prop where
  detect {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
      {i : RootI K} {cmp : Comparison K n} {S : Marks K} (D : KeyData i cmp S)
      (H : ℕ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (δ : ℝ), 0 < δ →
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (w : Fin m → ℕ) (U : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (U j)) →
      (∀ j, B ≤ w j) →
      (∀ j k, j < k → B * w j ≤ (w k : ℝ)) →
    ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ) (β : ℓ × Fin m →₀ ℕ) (G : ℝ),
      G = blockMass e w β →
      B ≤ G →
      (∀ j, B * w j ≤ G) →
    ∀ f : MvPolynomial (ℓ × Fin m) ℂ,
      coeff β f ≠ 0 →
      (∀ d, ∃ z : ℤ, coeff d f = z) →
      (∀ d, ‖coeff d f‖ ≤ exp (c * G)) →
    ∃ d, SameGrade e β d ∧ laneMass w d (e D.k) ≤ δ * G ∧
      exp (-C * G) ≤ ‖coeff d (pump e (fun j ↦ D.HighX H (U j)) f)‖

end OAI.NumberTheory.Transcendence.CurvePeriods
