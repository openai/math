module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Basic.Real.Basic

/-!
# Coherent battery tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- Coherent battery tails: one battery containing every prefix, with compatible tails. -/
def Tails (r : C → ℝ) : Prop :=
  ∀ A : ℕ → C, (∀ n, r (A n) = 1) →
    ∃ B : ℕ → C, (∀ n, r (B n) = 1) ∧ (∀ n, Nonempty (IsoA (B n) (A n ⊗ₒ B (n+1))))

end OAI.NumberTheory.Langlands.Transverse
