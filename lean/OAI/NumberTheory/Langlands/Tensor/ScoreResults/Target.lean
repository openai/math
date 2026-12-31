module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Limit

/-!
# Rules for scores

Common target, P1 `tensor:scores`, P7 `Wv:price:scores`, for prices
satisfying the laws (as in our comparison theorem).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

variable {X K : Type} [Field K]

/-- Some rules or manuscript specializations beyond `ScoreLaw`. -/
structure Extra (p : Price X K) (τ : Tariff K) : Prop where
  /-- Realization by diagonal scaling at local sites. -/
  realize : ∀ {α ι} [Finite α] [Fintype ι] {A : Format X α} (S : Letters A ι)
    (t : α → K) (d : ι → α → K),
    (∀ i j k, A.eqAt (S.place i) j k → d i j = d i k) →
    (∀ i j, τ.charge (d i j) = S.weight i j) →
      p.eval A (fun j => (∏ i, d i j) * t j) = p.score A t S.score
  /-- Joint convexity, for finite-place or geometric prices. -/
  joint : τ.side = 0 → ∀ {Y α} [Finite α] {A : Format Y α} (t : α → K)
    {σ ψ}, A.LocalSum σ → A.LocalSum ψ →
    ∀ (x y z : Y → X) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (∀ i, p.gap τ (x i) (z i) = b * p.gap τ (x i) (y i)) →
    (∀ i, p.gap τ (z i) (y i) = a * p.gap τ (x i) (y i)) →
      p.score (A.map z) t (fun i => a * σ i + b * ψ i) ≤
        ↑a * p.score (A.map x) t σ + ↑b * p.score (A.map y) t ψ
  /-- Exact price under positive dilation. -/
  dilate : ∀ [SMul ℝ X], p.Homogeneous →
    ∀ {r : ℝ}, 0 < r →
    ∀ {α} [Finite α] {A : Format X α} (t : α → K) {σ}, A.LocalSum σ →
      p.score (A.map (r • ·)) t (fun i => r * σ i) = ↑r * p.score A t σ
  /-- P7 variant of the ordinary sum bound, for m ≥ 1 terms. -/
  sum : ∀ {ι α : Type} [Finite ι] [Nonempty ι] [Finite α] (s : Finset X), s.Nonempty →
    ∀ {A : Format X α}, A.On s →
    ∀ (t : ι → α → K) {σ}, A.LocalSum σ →
      p.score A (fun i => ∑ᶠ k, t k i) σ ≤
        soft (p.width τ s + τ.side) (fun k => p.score A (t k) σ) +
          ↑(s.card * τ.side * Real.log (Nat.card ι))
  /-- Cost of local matrix between scored legs (any spectator register). -/
  matrix : τ.side = 0 →
    ∀ {α β γ} [Finite α] [Finite β] [Finite γ] (x : X) {C : Format X γ}
      (M : Matrix β α K) (σ : α → ℝ) (ψ : β → ℝ) (t : α × γ → K)
      {η}, C.LocalSum η →
      p.score ((Format.single x).prod C) (act M t) (fun z => ψ z.1 + η z.2) ≤
        p.score ((Format.single x).prod C) t (fun z => σ z.1 + η z.2) +
          ⨆ z : β × α, (τ.charge (M z.1 z.2) + ↑(ψ z.1 - σ z.2))
  /-- Comparison persists (e.g. over any integrality ring). -/
  compare : ∀ {R L : Type} [CommSemiring R] [Field L]
    {q : Price X L} {υ}, q.Law υ →
    ∀ (f : R →+* K) (g : R →+* L),
    (∀ {α} [Finite α] (A : Format X α) (t : α → R),
      p.eval A (f ∘ t) ≤ q.eval A (g ∘ t)) →
    ∀ {α} [Finite α] {A : Format X α} (t : α → R) {σ}, A.LocalSum σ →
      p.score A (f ∘ t) σ ≤ q.score A (g ∘ t) σ
  /-- Local comparison at a finite place. -/
  integral : τ.side = 0 →
    ∀ {L : Type} [Field L] {H : Price X L}, H.Law .trivial →
    ∀ (f : L →+* K),
    (∀ {α} [Finite α] (A : Format X α) (t : α → L),
      p.eval A (f ∘ t) ≤ H.eval A t + τ.vec (f ∘ t)) →
    ∀ {α} [Finite α] {A : Format X α} (t : α → L),
    (∀ i, τ.abs (f (t i)) ≤ 1) →
    ∀ {σ}, A.LocalSum σ →
      p.score A (f ∘ t) σ ≤ H.score A t σ

structure ScoreRules : Prop where
  sectors : SectorLimit
  law : ∀ {X K} [Field K] {p : Price X K} {τ},
    p.Law τ → p.ScoreLaw τ ∧ Extra p τ
  reduction : ScoredReduction

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
