module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Format
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
public import OAI.NumberTheory.Vojta.Unbounded.LocalRadical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {idx : β → α → γ} {τ σ : Type} [Fintype τ]

/-- Local splitting specification. -/
structure Splits (E : ℕ) (r : τ → γ → ℕ) (a : γ → K)
    (v : Place K) (D : τ → ℝ) : Prop where
  nonneg (e) : 0 ≤ D e
  budget : ∑ e, D e ≤ localRad a v + (∑ j, lam a v j) / E
  split (j) : ∑ e, r e j * D e = lam a v j

/-- Budget per digit: H/k with padding in increments of H/(kE). -/
def pad (E k : ℕ) (H i : ℝ) : ℝ :=
  (1 + i / E) * (H / k)

/-- Digit size and local splitting with factor bounds.

Here H is to be projective height of `a`. We require the factors to be
small by the losses D, relative to budgets funded by digit-lengths. -/
structure Matches {E k : ℕ} (F : ProbePlan idx τ σ E k)
    (a : γ → K) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  small : ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (pad E k H 3)
  factors : ∀ v : Place K, ∃ D, Splits E F.mult a v D ∧ ∀ e,
    v.abv (MvPolynomial.aeval z (F.g e)).val ≤
      Real.exp (arch v (F.len e * pad E k H 2) - D e)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
