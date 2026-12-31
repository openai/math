module

public import OAI.NumberTheory.Langlands.Param.Embedding

/-!
# Approximate roots suffice for extension
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Param

/-- Integral monic polynomials have uniformly small values. -/
def Approx {F S : Type} [NormedField F] (R : Subalgebra F (S → F)) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : ℕ → S → F,
    (∀ i < n, a i ∈ R) → (∀ i < n, ∀ x, ‖a i x‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ∃ f ∈ R, (∀ x, ‖f x‖ ≤ 1) ∧
        ∀ x, ‖f x ^ n + ∑ i ∈ Finset.range n, a i x * f x ^ i‖ ≤ ε

def ApproxTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {F S : Type} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] (_ : ∃ a : F, 0 < ‖a‖ ∧ ‖a‖ < 1)
    {R : Subalgebra F (S → F)}, Uniform R →
    (∀ f ∈ R, ∃ g ∈ R, ∀ x, g x ^ p = f x) →
    Approx R → HasRoots R

end OAI.NumberTheory.Langlands.Param
