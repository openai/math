module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Support
public import OAI.NumberTheory.Langlands.WeilHeight

/-! G:split. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

open Real

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : ZpMatRep ℓ (AbsGal ℚ) ι)

/-- Strong charpoly conclusion for every good prime. -/
def ArithmeticData : Prop :=
  ∃ (E : IntermediateField ℚ ℚ_[ℓ]) (C : ℕ) (d : ℕ) (exc : Set Nat.Primes) (A : ℝ),
    FiniteDimensional ℚ E ∧ 0 < C ∧ 0 < d ∧
    (∀ s : Finset Nat.Primes, ↑s ⊆ exc →
      ∑ p ∈ s, log p.val / p.val ≤ A) ∧
    ∀ p : Nat.Primes, p.val ≠ ℓ →
      V.qpRep.UnramifiedAt (FinPlace.ratEquiv.symm p) →
      ∀ n : ℕ, ∃ x : E,
        (x : ℚ_[ℓ]) = ((V (fr p)).charpoly.coeff n : ℤ_[ℓ]) ∧
        weilHeight x ≤ C * (1 + log p.val)^C ∧
        (p ∉ exc → IsIntegral ℤ (d*x))

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
