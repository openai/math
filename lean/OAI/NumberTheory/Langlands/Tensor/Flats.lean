module

public import OAI.NumberTheory.Langlands.Tensor.Rules
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Flats in an abstract tensor spectrum -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Euclidean spaces of each finite dimension are realized in the spectrum. -/
def Comparisons.Flats {K} [Field K] (R : Comparisons K) : Prop :=
  ∀ k : ℕ, ∃ p : Price (EuclideanSpace ℝ (Fin k)) K,
    p.MetricLaw .trivial ∧ p.Respects R

class FlatsAPI : Prop where
  general : ∀ {K} [Field K] {R : Comparisons K}, R.Flats →
    ∀ (X : Type) [SeminormedAddCommGroup X] [InnerProductSpace ℝ X],
      ∃ p : Price X K, p.MetricLaw .trivial ∧ p.Respects R
  ascend : ∀ {K L} [Field K] [Field L] {R : Comparisons K} {S : Comparisons L},
    R.Flats → S.Rules → S.Saturated → ∀ (f : K →+* L),
      (∀ {X α β} [Finite X] [Nonempty X] [Finite α] [Finite β]
        {A : Format X α} {B : Format X β} {t : α → K} {u : β → K},
        S (.mk A (f ∘ t)) (.mk B (f ∘ u)) → R (.mk A t) (.mk B u)) → S.Flats

alias Comparisons.Flats.general := FlatsAPI.general
alias Comparisons.Flats.ascend := FlatsAPI.ascend

end OAI.NumberTheory.Langlands.Tensor
