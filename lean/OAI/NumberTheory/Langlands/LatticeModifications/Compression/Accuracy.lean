module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit

/-!
# Accuracy budgets

In several quantitative statements the constants aren't important, but
their polynomial nature is. We use a simple convention: L≥2 bounds hypothesized
sizes (e.g. log sizes, dimension, constants). For output accuracy 1/L,
it's sufficient that the input tolerance ε satisfy `Accuracy K L ε`, i.e.
ε ≤ 1/L^K, with K a universal constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

structure Accuracy (K : ℕ) (L ε : ℝ) : Prop where
  two : 2 ≤ L
  pos : 0 < ε
  small : ε * L^K ≤ 1

variable {ι B : Type} [Fintype ι] [AddCommGroup B]

/-- A lattice admits a basis with inverse norm ≤ c in σ coordinates. -/
def Wide (J : ML ι B) (σ : ι → ℝ) (c : ℝ) : Prop :=
  ∃ P : V ι ≃ₗ[ℝ] V ι, J.IsBasis P ∧ ∀ x, ‖x‖ ≤ c * ‖scaled σ (P x)‖

end OAI.NumberTheory.Langlands.LatticeModifications.Compression

