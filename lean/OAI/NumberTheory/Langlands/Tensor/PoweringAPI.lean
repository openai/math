module

public import OAI.NumberTheory.Langlands.Tensor.Modular
public import OAI.NumberTheory.Langlands.Tensor.SpectrumAPI

/-! # Powering criterion for modular comparison -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter

/-- If demand powers can be approximated at arbitrarily good
precisions (and large exponents) by tensors that pass the ordinary
spectral tests against the supply powers up to an arbitrarily small slack
in the rate, then we have a modular comparison. We require a mild
bits bound on the approximants (polynomial suffices), but in particular
no height control on any ordinary restrictions witnessing the spectral
inequalities. -/
class PoweringAPI : Prop where
  powering : ∀ {X K} [Finite X] [Nonempty X] [Field K] [NumberField K]
    {α} [Finite α]
    {A : Format X α}, A.IsFull → ∀ {t : α → K}, (∀ i, IsIntegral ℤ (t i)) →
    ∀ {y : Test X K}, y ≠ 0 →
    (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∃ᶠ n : ℕ in atTop,
      ∃ u,
        (∀ i, Modular.Error (tpow t n i - u i) (-c * n)) ∧
        (∀ i, Modular.Bits (u i) ((n : ℝ) ^ k)) ∧
        ∀ p ∈ spectrum X K 1, p.eval (A.pow n) u ≤ p (y ^ n) + ↑(ε * n)) →
    Modular (Test.mk A t) y

end OAI.NumberTheory.Langlands.Tensor
