module

public import OAI.NumberTheory.Transcendence.Eff.PrimesDefs
public import OAI.NumberTheory.Transcendence.Eff.Search

/-! Effectively enumerate prime numbers. -/

public section
namespace OAI.NumberTheory.Transcendence.Effective.PrimesEff

@[effect] lemma prime : Eff Nat.Prime := by
  eff_intro n
  rw [Nat.prime_def_lt]
  eff

@[effect] lemma primes : Can (enumerate Nat.Primes ∧ₑ decEqE Nat.Primes) := by
  eff_change (enumerate (Subtype Nat.Prime) ∧ₑ decEqE (Subtype Nat.Prime))
  eff

@[effect] lemma coe : Eff (fun p : Nat.Primes => (p : ℕ)) := by
  eff_intro (p, h)
  eff_apply h

@[effect] lemma mk : Eff (fun n h => (⟨n,h⟩ : Nat.Primes)) := by
  eff_intro (n, h) _
  eff_apply h

@[effect] lemma pow : Can (ALL (M : Type*) [Monoid M] [ERep M],
    getE (fun (x : M) (n : ℕ) => x ^ n) ⟶ₑ getE (fun (x : M) (p : Nat.Primes) => x ^ p)) := by
  eff_intro _ _ _ _ x p
  eff_change getE (x ^ (p : ℕ))
  eff

end OAI.NumberTheory.Transcendence.Effective.PrimesEff
