module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play

/-!
# Coins for masks

A balanced clear idempotent on one row. We also record a height
inequality when multiplying by a clear idempotent on a disjoint word.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)

/-- Single fair coin. -/
def HasCoin : Prop :=
  ∃ j, ∃ x ∈ d.onWord {j}, IsIdempotentElem x ∧ s.Clear x ∧
    s.rank x = 1/2 ∧ s.rank (1-x) = 1/2

/-- Cost of taking a slice by a projector. -/
def SliceBound : Prop :=
  ∀ {I J x y}, Disjoint I J → x ∈ d.onWord I → y ∈ d.onWord J →
    IsIdempotentElem x → s.Clear x → s.rat y →
      s.height (x*y) ≤ s.rank x * s.height y


open Filter Topology

/-- Closedness/completeness at bounded height in a word. -/
def CompleteWord : Prop :=
  ∀ (I) (b : ℝ) (f : ℕ → d.R),
    (∀ n, f n ∈ d.onWord I ∧ s.Strict (f n) ∧ s.height (f n) ≤ b) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, s.rank (f m - f n) ≤ ε) →
    ∃ g ∈ d.onWord I, s.Strict g ∧ s.height g ≤ b ∧
      Tendsto (fun n => s.rank (f n - g)) atTop (𝓝 0)

/-- Merge countably many physical rows to a single row. -/
def Reshuffle : Prop :=
  ∀ (I : Set P.I), I.Countable →
    ∃ (i : P.I) (f : d.R →ₐ[k] d.R), s.Pres s 1 f ∧
      ∀ (J : Finset P.I), (J : Set P.I) ⊆ I → ∀ x ∈ d.onWord J, f x ∈ d.onWord {i}

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
