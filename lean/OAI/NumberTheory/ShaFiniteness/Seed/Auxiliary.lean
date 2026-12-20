module

public import OAI.NumberTheory.ShaFiniteness.Twist.Approx

/-!
# Auxiliary point input to the two prescribed reductions

A point of very small height, over a field with controlled degree,
discriminant, and local containment. Abstract interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module Filter

def twoOrThree (q : Nat.Primes) : ℕ := if q.val = 2 then 3 else 2

def Auxiliary : Prop :=
  ∀ (E : Geo) (S : Finset Nat.Primes), (∀ q ∉ S, E.Good q) →
  ∀ᶠ u in large, ∀ (p : Nat.Primes) (M : ℕ) (T : Twist E),
    Input E S u p M T →
    (∃ (L : Amb) (_ : NumberField L), T.Defined L 0 ∧ grid M ≤ Defined E L ∧
      adelicCost L ≤ u.P ^ 210) →
    ∃ (K : Amb) (_ : NumberField K) (P : Pt), T.Defined K P ∧
      P ∈ Algebraic E ∧ height E P ≤ exp (-u.P) ∧ finrank ℚ K ≤ M^2 ∧ adelicCost K ≤ u.P ^ 220 ∧
      ∀ q ∈ insert p S, ∀ e : Pad q, ∃ j : ℕ, ∀ g : AutC, Fixes g (padQ e) →
        (∀ A ∈ grid ((twoOrThree q)^j), E.auto g A = A) → Fixes g K

end Seed
end OAI.NumberTheory.ShaFiniteness
