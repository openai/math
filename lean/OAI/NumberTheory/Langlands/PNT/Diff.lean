module

public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import Mathlib.Data.Nat.Factorization.Basic

/-! Discriminant laws at individual primes (interface). -/

@[expose] public section

noncomputable section
open NumberField Real Module

namespace OAI.NumberTheory.Langlands.PNT

variable (K : Type) [Field K] [NumberField K]

/-- Normalized p-part of the discriminant, unweighted. -/
def pDiff (p : Nat.Primes) : ℝ :=
  ((discr K).natAbs.factorization p : ℝ) / finrank ℚ K

lemma pDiff_nonneg (p : Nat.Primes) : 0 ≤ pDiff K p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

class PDiffLaws : Prop where
  logRD_eq_sum {K : Type} [Field K] [NumberField K] {s : Finset Nat.Primes}
    (h : UnramifiedOutside K s) :
    logRD K = ∑ p ∈ s, pDiff K p * log (p : ℕ)
  pDiff_eq {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K) :
    pDiff K v.p = (absDiffExp v.Comp : ℝ) / absRamIndex v.Comp
  pDiff_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    pDiff K p ≤ 1 + ((finrank ℚ K).factorization p : ℝ)

export PDiffLaws (logRD_eq_sum pDiff_eq pDiff_le)

end OAI.NumberTheory.Langlands.PNT
