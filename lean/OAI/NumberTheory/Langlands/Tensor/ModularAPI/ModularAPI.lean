module

public import OAI.NumberTheory.Langlands.Tensor.Modular

/-! # Interface for modular comparison -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

class ModularAPI : Prop where
  rules : ∀ {K} [Field K] [NumberField K],
    Comparisons.Rules (Modular (K := K))
  saturated : ∀ {K} [Field K] [NumberField K],
    Comparisons.Saturated (Modular (K := K))
  simulation : ∀ {K} [Field K] [NumberField K],
    Comparisons.Simulation (Modular (K := K))
  reflect : ∀ {K X} [Field K] [NumberField K] [Finite X] [Nontrivial X] {m n : ℕ},
    Modular (m : Test X K) (n : Test X K) → m ≤ n
  rational : ∀ {K X} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {α β} [Finite α] [Finite β]
    {A : Format X α} {B : Format X β} {t : α → ℚ} {u : β → ℚ},
    Modular (Test.mk A (algebraMap ℚ K ∘ t)) (Test.mk B (algebraMap ℚ K ∘ u)) →
    Modular (Test.mk A t) (Test.mk B u)

end OAI.NumberTheory.Langlands.Tensor
