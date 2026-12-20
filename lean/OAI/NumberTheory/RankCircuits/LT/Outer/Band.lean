module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open Filter

/-- Weak Rankin-type upper bound for products over good primes, on
geometric bands of integers. -/
def Band (t : Primes → ℂ) (S : Set Primes) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ V : Finset (Finset Primes),
    (∀ s ∈ V, (∀ q ∈ s, q ∈ S) ∧ (∏ q ∈ s, (q : ℝ)) ∈ Set.Ico x (c * x)) →
    (∑ s ∈ V, ∏ q ∈ s, (‖t q‖ ^ 2 / (q : ℝ))) ≤ C

lemma prod_injective :
    Function.Injective (fun s : Finset Primes => ∏ q ∈ s, (q : ℕ)) := by
  have h (p : Primes) (s : Finset Primes) : p.val ∣ ∏ q ∈ s, (q : ℕ) ↔ p ∈ s := by
    rw [p.prop.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨q,hq,d⟩
      have e : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp d)
      exact e ▸ hq
    · exact fun hp => ⟨p, hp, dvd_refl _⟩
  intro s t e
  ext p
  dsimp only at e
  rw [← h, ← h, e]
