module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-! # A diagonal matrix test for strictness -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Type} {P : Pool W} {d : Model k P}

/-- Suppose arbitrarily many copies of x can be put on a diagonal, and each
such matrix approximated by a strict matrix at p with error of uniformly
bounded factor rank. Then x is strict at p. -/
def DiagonalTest (d : Model k P) (s : Scores A d.R) : Prop :=
  ∀ (p) (x : d.R), s.rat x → ∀ m : ℕ,
  (∀ n : ℕ, ∃ (σ : Fin n → P.Move)
      (a : Fin n → Fin m → d.R) (b : Fin m → Fin n → d.R),
    ∀ i j : Fin n,
      s.StrictAt p ((if i = j then d.move (σ i) x else 0) - ∑ k, a i k * b k j)) →
  s.StrictAt p x
