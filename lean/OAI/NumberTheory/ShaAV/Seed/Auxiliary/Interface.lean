module

public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.Poincare.Simple
public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaFiniteness.Pad.API


public section

namespace SAV.Auxiliary

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Module Real

class Theory : Prop where
  origin (X : AV) [X.Standard] [X.Simple] [X.Algebraic] (F : Amb) [NumberField F]
      (d : X.Defined F) (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (T : Twist (X.auto d)), T.Killed m →
      ∀ p : Nat.Primes, C ≤ p.val → p.val ≤ m →
      ∃ (u : X) (L : Amb) (_ : NumberField L),
        F ≤ L ∧ T.Defined L u ∧ X.Rat alg u ∧
        (m : ℝ)^2 * X.height u ≤ C * (1 + log m)^2 ∧
        log (finrank ℚ L) ≤ C * (1 + log m) ∧
        adelicCost L ≤ C * (1 + log m)^2 ∧
        Unram L p ∧
        ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ C

end SAV.Auxiliary
