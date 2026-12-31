module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem

/-!
# Peak lanes

Interface: independent translates (P7). `l` approximates log Λ.
`q` grows faster than log T but slower than T.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real Filter

@[expose] public section

open Frequency

structure Lanes (α : ℝ) (a : FinPlace ℚ → ℂ) (k : ℕ) (μ T q l : ℝ) where
  lane : Fin k → ℝ → ℂ
  compact (j y) : μ < |y - T| → lane j y = 0
  bound (j y) : ‖lane j y‖ ≤ exp ((1/2 - α) * T - l - 100*q)
  mesh (j y y') : |y - y'| ≤ exp (-T^2 - exp l) →
    ‖lane j y - lane j y'‖ ≤ exp (-T^2/2)
  peak (i : Fin k) (u : ℝ) : |u - i.val| ≤ exp (-4*q) →
    ∃ ρ : ℂ, ‖ρ‖ = 1 ∧ ∀ j : Fin k,
      ‖(∑' p : FinPlace ℚ, (log p.q / p.q : ℝ) * a p * lane j (log p.q + u)) -
        if i = j then ρ else 0‖ ≤ exp (-2*q)

/-- Extraction from failure. Only bounds on the signal, without the Galois datum.
Coefficients can be complex and exponent α of either sign. -/
def Peaks : Prop :=
  ∀ (Φ : Set (ℝ → ℂ)) (α : ℝ) (a : FinPlace ℚ → ℂ),
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ p, ‖a p‖ ≤ C₀ * (p.q : ℝ)^α) →
    Family Φ → Premise Φ α a → ¬ Error Φ (α - 1/2) (signal a) →
    ∀ k : ℕ, 0 < k → ∃ μ : ℝ, 1 ≤ μ ∧ ∀ C : ℝ, 2 ≤ C → ∃ T q l : ℝ,
      C ≤ T ∧ C * log T ≤ q ∧ C*q ≤ T ∧ 0 ≤ l ∧ l ≤ T/2 - 100*q ∧
      Nonempty (Lanes α a k μ T q l)

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
