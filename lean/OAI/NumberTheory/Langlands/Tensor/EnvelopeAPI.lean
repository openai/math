module

public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI

/-! # Soft envelopes -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K]

/-- Preserve uniform cost bounds on operators (full input). -/
def InheritsCost (q p : Price X K) : Prop :=
  ∀ ⦃α β⦄ [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    {M : Matrix β α K} {a}, A.IsFull → p.CostLE A B M a → q.CostLE A B M a

/-- There is a decomposition of cost strictly less than r,
within the given format. -/
def SplitsBelow (p : Price X K) (w : ℝ) {α} [Finite α] (A : Format X α)
    (t : α → K) (r : WithBot ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (u : ι → α → K),
    (∀ a, ∑ᶠ i, u i a = t a) ∧ soft w (fun i => p.eval A (u i)) < r

end OAI.NumberTheory.Langlands.Tensor.Price

namespace OAI.NumberTheory.Langlands.Tensor

/-- Soft-envelope extraction. Starting with no ordinary sum bound on p,
charge soft maximum with parameter w to sum decomposition costs. For
each fixed test x extract q attaining the regularized envelope rate on x;
formulated here as an upper bound for that rate. -/
class EnvelopeAPI : Prop where
  envelope : ∀ {X K} [Field K] [Nonempty X] {τ} {p : Price X K},
    p.MatrixLaw τ → p 1 = 0 → p.Subadd →
    ∀ {w : ℝ}, 2 * τ.side ≤ w → ∀ (x : Test X K),
    ∃ q : Price X K, q.WeakLaw τ ∧ (∀ z, q z ≤ p z) ∧ q.InheritsCost p ∧
      ∀ r : ℝ, q x < ↑r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ {α} [Finite α] {A : Format X α} {t : α → K},
          A.IsFull → Test.mk A t = x ^ n → p.SplitsBelow w A t ↑(n * r : ℝ)

alias Price.MatrixLaw.envelope := EnvelopeAPI.envelope

end OAI.NumberTheory.Langlands.Tensor
