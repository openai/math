module

public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison

/-! # Extension to a complete geodesic space -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Segments exist. -/
def HasSegments (X : Type) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∃ z : X, dist x z = b * dist x y ∧ dist z y = a * dist x y

class ExtensionAPI : Prop where
  extension : ∀ {X K} [Field K] [Nonempty X] {p : Price X K} {τ},
    p.Law τ → τ.side = 0 →
    ∃ (Y : Type) (_ : MetricSpace Y), CompleteSpace Y ∧ HasSegments Y ∧
      ∃ (q : Price Y K), q.MetricLaw τ ∧ ∃ f : X → Y, q.along f = p

alias Price.Law.extension := ExtensionAPI.extension

end OAI.NumberTheory.Langlands.Tensor
