module

public import OAI.NumberTheory.Langlands.Tensor.BasicAdelic
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Format.Local

/-!
# Scored budget

An application of the (unscored) gap budget and sector formula to
tensors with integral entries and a score-penalized Frobenius bound,
for Papers I, VII.

Closure in `BudgetClosure`.
-/

public section
namespace OAI.NumberTheory.Langlands.Tensor

open MeasureTheory

set_option autoImplicit false

/-- Scored geometric price bound in terms of local scored prices
at measured finite places, with a common scale `c`. -/
class ScoreBudgetAPI : Prop where
  le :
    ∀ {X K : Type} [PseudoMetricSpace X] [Field K] [NumberField K]
      {H : Price X K}, H.MetricLaw .trivial →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (v : ι → FinPlace K), Function.Injective v →
    ∀ {L : ι → Type} [∀ i, Field (L i)]
      {f : ∀ i, K →+* L i} {τ : ∀ i, Tariff (L i)}
      {μ : ∀ i, ProbabilityMeasure (Price X (L i))},
      (∀ i, Price.LawCompares (μ i) H (f i) (τ i)) →
      H.Budget (fun i ↦ (v i).toPlace) f τ μ →
      (∀ i z, (τ i).abs (f i z) = (v i).toPlace.abv z) →
    ∀ {c : ℝ}, 0 < c → (∀ i, (τ i).scale = c) →
    let W := ∑ i, (v i).toPlace.weight
    ∀ {α : Type} [Finite α] {A : Format X α} {t : α → K} {x y : α → ℝ},
      A.LocalSum x → A.LocalSum y →
      (∀ w : FinPlace K, ∀ a, w.toPlace.abv (t a) ≤ 1) →
    ∀ {E : ℝ},
      (∀ σ : K →+* ℂ, (∑ᶠ a, ‖σ (t a)‖ ^ 2 *
        Real.exp (2 * (y a - x a) * W / c)) ≤ Real.exp (2 * E)) →
    ∀ (u : ∀ i, Price X (L i) → ℝ),
      (∀ i, Integrable (u i) (μ i)) →
      (∀ i, ∀ᵐ p : Price X (L i) ∂(μ i).toMeasure, p.score A (f i ∘ t) x ≤ ↑(u i p)) →
      H.score A t y ≤
        ↑(((∑ i, (v i).toPlace.weight * ∫ p, u i p ∂(μ i)) + c * E) / W)

end OAI.NumberTheory.Langlands.Tensor
