module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.BaseChange
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SizeBounds

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open NumberField Filter
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ K σ : Type} [Field K] [NumberField K]

/-- Positive excess relative to the linear forms bound before adding
the field cost. -/
def Win [Fintype α] [Fintype γ] (idx : β → α → γ) (E : ℕ)
    (a : γ → K) : Prop :=
  ∃ sel : Place K → β,
    factor α γ E * projectiveHeight a + radical a <
    mean (fun v => ∑ i, lam a v (idx (sel v) i))

/-- Size bound as required by the finite obstruction. -/
def Modest (k : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop :=
  ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (2 * H / k)

/-- Probe-saving theorem. -/
def SavingsBound : Prop :=
  ∀ (α β γ : Type)
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Fintype γ] [Nonempty γ]
    (idx : β → α → γ) (E : ℕ) (ρ : ℝ),
  10 * card α ≤ E → 0 < ρ → ρ ≤ 1 / (10 * E : ℝ) →
  ∀ᶠ k : ℕ in atTop,
    ∃ (τ σ : Type) (_ : Fintype τ) (_ : DecidableEq τ)
      (_ : Fintype σ) (_ : DecidableEq σ) (_ : Nonempty σ)
      (plans : Set (ProbePlan idx τ σ E k)), plans.Finite ∧
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
      C * fieldLoss K ≤ projectiveHeight a → (∀ j, a j ≠ 0) → Win idx E a →
      ∃ F ∈ plans, ∃ z : σ → 𝓞 K,
        (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧
        Modest k (projectiveHeight a) z ∧
        ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
