module

public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.PlacesBasic

/-! A discriminant bound away from p. -/

public section

open Module Real

namespace OAI.NumberTheory.Langlands.PNT

class AwayDiscBound : Prop where
  away {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {s : Finset Nat.Primes}
    (h : UnramifiedOutside K s) (p : Nat.Primes) (v : FinPlace K) (hv : v.p = p)
    (b k : ℕ) (hd : finrank ℚ K = b * p.val ^ k) :
    logRD K ≤ (absDiffExp v.Comp : ℝ) / absRamIndex v.Comp * log p.val +
      log b + ∑ q ∈ s, log q.val

end OAI.NumberTheory.Langlands.PNT
