module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Format.Hist
public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Rules for scored prices

API for Paper I Lemma `tensor:scores` and Paper VII `Wv:price:scores` (rules
not involving Euclidean geometry or reduction). Use under `[ScoreAPI]`
via `hp.score` for `hp : p.Law τ`. Closure in `ScoresClosure`.

In a format, we use *total* scores per entry. They should be valid:
expressible by a sum over sites (plus a constant), `Format.LocalSum`.
The key sector criterion characterizes the price via powered subsets
defined by local histogram counts. It also works after moving or merging
the sites, with the original sectors.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor
namespace Price

variable {X K : Type} [Field K]

/-- General rules including at infinite places. -/
structure ScoreLaw (p : Price X K) (τ : Tariff K) : Prop where
  /-- Sector upper bound criterion. `Y` may be the set indexing the legs
  of the tensor: may take `Y = X, f = id` if not separating legs. -/
  sector : ∀ {Y α} [Finite α] (f : Y → X) {A : Format Y α} (t : α → K)
    {σ}, A.LocalSum σ → ∀ c,
    (p.score (A.map f) t σ ≤ c ↔
      ∀ {ι} [Finite ι] [Nonempty ι] (j : ι → α),
        p.eval (Format.pi fun _ : ι => A.map f)
            ((A.sector j).indicator fun k => ∏ᶠ i, t (k i)) +
          ↑(∑ᶠ i, σ (j i)) ≤ (Nat.card ι : WithBot ℝ) * c)

  const : ∀ {α} [Finite α] (A : Format X α) (t : α → K) (c : ℝ),
    p.score A t (fun _ => c) = p.eval A t + c
  bot_iff : ∀ {α} [Finite α] {A : Format X α} {t : α → K} {σ},
    p.score A t σ = ⊥ ↔ t = 0
  mono : ∀ {α} [Finite α] {A : Format X α} {t : α → K} {σ ψ : α → ℝ},
    A.LocalSum ψ →
    ∀ (c : ℝ), (∀ i, t i ≠ 0 → σ i ≤ ψ i + c) →
      p.score A t σ ≤ p.score A t ψ + c
  pad : ∀ {α β} [Finite α] [Finite β] {A : Format X α} {t : α → K}
    {B : Format X β} {u : β → K} {σ ψ} (f : α → β), Pads A t B u f →
    A.LocalSum σ → B.LocalSum ψ → (∀ i, t i ≠ 0 → σ i = ψ (f i)) →
      p.score A t σ = p.score B u ψ
  prod : ∀ {α β} [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    (t : α → K) (u : β → K) {σ ψ}, A.LocalSum σ → B.LocalSum ψ →
      p.score (A.prod B) (fun i => t i.1 * u i.2) (fun i => σ i.1 + ψ i.2) =
        p.score A t σ + p.score B u ψ
  pi : ∀ {ι} {α : ι → Type} [Finite ι] [∀ i, Finite (α i)]
    (A : ∀ i, Format X (α i)) (t : ∀ i, α i → K) (σ : ∀ i, α i → ℝ),
    (∀ i, (A i).LocalSum (σ i)) →
    p.score (Format.pi A) (fun j => ∏ᶠ i, t i (j i)) (fun j => ∑ᶠ i, σ i (j i)) =
      ∑ᶠ i, p.score (A i) (t i) (σ i)
  direct : ∀ {ι} {α : ι → Type} [Finite ι] [∀ i, Finite (α i)]
    (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
    (hA : ∀ i, (A i).On s) (t : ∀ i, α i → K) (σ : ∀ i, α i → ℝ),
    (∀ i, (A i).LocalSum (σ i)) →
    p.score (Format.direct s hs A hA) (fun j => t j.1 j.2) (fun j => σ j.1 j.2) =
      soft (p.width τ s + τ.side) (fun i => p.score (A i) (t i) (σ i))
  sum_le : ∀ {ι α : Type} [Finite ι] [Finite α] (s : Finset X) (_ : s.Nonempty)
    {A : Format X α} (_ : A.On s) (t : ι → α → K) {σ}, A.LocalSum σ →
    p.score A (fun i => ∑ᶠ k, t k i) σ ≤
      soft (p.width τ s + (s.card + 1) * τ.side) (fun k => p.score A (t k) σ)
  diag : ∀ {α} [Finite α] (s : Finset X) (hs : s.Nonempty)
    (t : α → K) (σ : α → ℝ),
    p.score (.diag s hs) t σ =
      soft (p.width τ s + τ.side) (fun i => τ.charge (t i) + σ i)
  entry_le : ∀ {α} [Finite α] (A : Format X α) (t : α → K) (σ : α → ℝ) (i : α),
    τ.charge (t i) + σ i ≤ p.score A t σ
  mask_le : ∀ {α} [Finite α] {A : Format X α} {P}, A.IsBox P →
    ∀ (t : α → K) (σ : α → ℝ), p.score A (P.indicator t) σ ≤ p.score A t σ
  face_le : ∀ {α} [Finite α] {A : Format X α} (t : α → K) {σ ψ},
    A.LocalSum σ → A.LocalSum ψ →
    ∀ (r : ℝ), (∀ i, t i ≠ 0 → r ≤ ψ i) →
      p.score A ({i | ψ i = r}.indicator t) σ ≤ p.score A t σ
  site_scale : ∀ {α} [Finite α] {A : Format X α} (x : X) (t d : α → K) {σ ψ},
    (∀ i j, A.eqAt x i j → d i = d j) →
    A.LocalSum σ → A.LocalSum ψ →
    (∀ i, t i ≠ 0 → τ.charge (d i) + σ i = ↑(ψ i)) →
      p.score A (fun i => d i * t i) σ = p.score A t ψ
  scalar_mul : ∀ {α} [Finite α] (A : Format X α) (t : α → K) (σ : α → ℝ) (c : K),
    p.score A (fun i => c * t i) σ = τ.charge c + p.score A t σ
  convex : ∀ {α} [Finite α] {A : Format X α} (t : α → K) {σ ψ},
    A.LocalSum σ → A.LocalSum ψ →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    p.score A t (fun i => a * σ i + b * ψ i) ≤
      ↑a * p.score A t σ + ↑b * p.score A t ψ
  move : ∀ {α β} [Finite α] [Finite β] (x y : X) (B : Format X β) (t : α × β → K) {σ},
    ((Format.single x).prod B).LocalSum σ →
    p.score ((Format.single y).prod B) t σ ≤
      p.score ((Format.single x).prod B) t σ +
        ↑(p.gap τ x y * Real.log (Nat.card α))

  -- Rules specific to geometric/nonarchimedean prices:
  /-- Contract over any common format. The total output score is bounded
  by the summed scores on every nonzero term of an entry. -/
  contract : τ.side = 0 →
    ∀ {α β γ} [Finite α] [Finite β] [Finite γ]
      {A : Format X α} {B : Format X β} {C : Format X γ}
      (t : α × γ → K) (u : γ × β → K) {σ ψ} (ω : α × β → ℝ),
      (A.prod C).LocalSum σ → (C.prod B).LocalSum ψ →
      (∀ i j k, t (i, k) * u (k, j) ≠ 0 → ω (i, j) ≤ σ (i, k) + ψ (k, j)) →
      p.score (A.prod B) (fun z => ∑ᶠ k, t (z.1, k) * u (k, z.2)) ω ≤
        p.score (A.prod C) t σ + p.score (C.prod B) u ψ
  sep : τ.side = 0 →
    ∀ {α} [Finite α] {A : Format X α} {t : α → K} {σ},
      A.IsFull → A.Sep t → A.LocalSum σ →
      p.score A t σ = ⨆ i, τ.charge (t i) + ↑(σ i)
  /-- Deterministic changes of letters, including merging them.
  Locality need only hold on supported entries. -/
  push_le : τ.side = 0 →
    ∀ {α β} [Finite α] [Finite β] {A : Format X α} (B : Format X β)
      (t : α → K) (f : α → β) {σ} (ψ : β → ℝ),
      A.LocalSum σ →
      (∀ x i j, t i ≠ 0 → t j ≠ 0 → A.eqAt x i j → B.eqAt x (f i) (f j)) →
      (∀ i, t i ≠ 0 → ψ (f i) ≤ σ i) →
      p.score B (fun j => ∑ᶠ i : {i // f i = j}, t i) ψ ≤ p.score A t σ
  /-- A matrix at one site; scores may include spectator legs. -/
  matrix_le : τ.side = 0 →
    ∀ {α β γ} [Finite α] [Finite β] [Finite γ] (x : X)
      {C : Format X γ} (t : α × γ → K) (M : Matrix β α K) {σ} (ψ : β × γ → ℝ)
      (c : WithBot ℝ),
      ((Format.single x).prod C).LocalSum σ →
      (∀ i j k, t (i, k) ≠ 0 →
        τ.charge (M j i) + ψ (j, k) ≤ ↑(σ (i, k)) + c) →
      p.score ((Format.single x).prod C) (act M t) ψ ≤
        p.score ((Format.single x).prod C) t σ + c

end Price

/-- API assumption for clients; theorem `scoreAPI` for closure. -/
class ScoreAPI : Prop where
  score : ∀ {X K} [Field K] {p : Price X K} {τ}, p.Law τ → p.ScoreLaw τ

theorem Price.Law.score [ScoreAPI] {X K} [Field K] {p : Price X K} {τ}
    (hp : p.Law τ) : p.ScoreLaw τ :=
  ScoreAPI.score hp

end OAI.NumberTheory.Langlands.Tensor
