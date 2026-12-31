module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Scheme
public import OAI.NumberTheory.Langlands.Tensor.ReductionAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI

/-!
# Sector limit and reduction of scores — target definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

open Filter
open scoped Topology

variable {X K α : Type} [Field K] [Finite α]
  {A : Format X α} {σ : α → ℝ}

def Scheme.numerator (c : Scheme A σ) (p : Price X K) (t : α → K)
    {n} (j : Fin n → α) : WithBot ℝ :=
  p.eval (power A n)
      ({k | c.sector k = c.sector j}.indicator fun k => ∏ᶠ m, t (k m)) +
    ↑(∑ᶠ m, σ (j m))

/-- The trial at power n (only considered for n ≥ 1).
Sectors indexed by a representative word, so no empty sectors, though
the price can still be bottom. Maximum over no sectors defined as bottom. -/
def Scheme.trial (c : Scheme A σ) (p : Price X K) (t : α → K) (n : ℕ) : WithBot ℝ :=
  ↑((n : ℝ)⁻¹) * ⨆ (j : Fin n → α), c.numerator p t j

def SectorLimit : Prop :=
  ∀ {X K : Type} [Nonempty X] [Field K] {p : Price X K} {τ}, p.Law τ →
    ∀ {α} [Finite α] {A : Format X α} {σ}, A.LocalSum σ →
    ∀ (c : Scheme A σ) (t : α → K),
      IsLUB (c.trial p t '' Set.Ici 1) (p.score A t σ) ∧
      Tendsto (c.trial p t) atTop (𝓝 (p.score A t σ))

/-- Limit and inequality at a reduction as in the reduction theorem. -/
def ScoredReduction : Prop :=
  ∀ {X K L R : Type} [Nonempty X] [SMul ℝ X] [Field K] [Field L]
      [CommRing R] {p : Price X K} {q : Price X L} {τ} {f : R →+* K} {g : R →+* L},
    p.Law τ → τ.side = 0 → p.Reduction τ f g q →
    ∀ {α} [Finite α] {A : Format X α} {σ}, A.LocalSum σ → ∀ (t : α → R),
      q.score A (g ∘ t) σ ≤ p.score A (f ∘ t) σ ∧
      Tendsto
        (fun r : ℝ =>
          ↑(r⁻¹) * p.score (A.map (r • ·)) (f ∘ t) (fun i => r * σ i))
        (𝓝[>] 0) (𝓝 (q.score A (g ∘ t) σ))

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
