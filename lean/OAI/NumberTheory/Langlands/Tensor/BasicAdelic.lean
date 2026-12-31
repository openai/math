module

public import OAI.NumberTheory.Langlands.Tensor.Height
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Adelic laws: the gap budget and the case before extending fields
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open MeasureTheory _root_.NumberField

variable {X K : Type} [Field K] [NumberField K]

/-- The gap budget, as inequalities for all finite sets. -/
def Price.Budget (H : Price X K) {ι : Type} (v : ι → Place K)
    {L : ι → Type} [∀ i, Field (L i)] (f : ∀ i, K →+* L i)
    (τ : ∀ i, Tariff (L i)) (μ : ∀ i, ProbabilityMeasure (Price X (L i))) : Prop :=
  ∀ {α} [Finite α] (A : Format X α) (t : α → K), t ≠ 0 →
    ∀ s : Finset ι,
      ∑ i ∈ s, (v i).weight * (∫ q : Price _ (L i), q.deficit H (f i) (τ i) A t ∂(μ i)) ≤ height t

/-- Which places are covered. -/
inductive Scope
  | all
  | finite

/-- Places in scope. -/
def Scope.includes (s : Scope) (v : Place K) : Prop :=
  match s, v with
  | .finite, .infinite _ => False
  | _, _ => True

variable [PseudoMetricSpace X]

/-- Unit-scale and other-scale laws, on the number field itself. -/
def Price.HasLaws (H : Price X K) (s : Scope) : Prop :=
  ∀ {ι : Type} (v : ι → Place K), Function.Injective v → (∀ i, s.includes (v i)) →
    ∀ (c : ι → ℝ) (hc : ∀ i, 0 < c i),
      let τ := fun i => (v i).tariffAt (c i) (hc i)
      ∃ μ : ι → ProbabilityMeasure (Price X K),
        (∀ i, Price.LawCompares (μ i) H (.id _) (τ i)) ∧
        H.Budget v (fun _ => .id _) τ μ

/-- Comparison on totally complex number fields before tower extension. -/
def BasicAdelic (X : Type) [PseudoMetricSpace X] [SMul ℝ X] (s : Scope) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K],
    ∃ H : Price X K, H.MetricLaw .trivial ∧ H.Homogeneous ∧ H.HasLaws s

end OAI.NumberTheory.Langlands.Tensor
