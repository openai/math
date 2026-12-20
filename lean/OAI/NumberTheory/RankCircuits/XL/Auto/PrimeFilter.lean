module

public import OAI.NumberTheory.RankCircuits.XL.Large
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# More on cofinite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter

lemma frequently_primes {P : Primes → Prop} :
    (∃ᶠ q in cofinite, P q) ↔ ∀ B : ℕ, ∃ q : Primes, B < q.val ∧ P q := by
  rw [Filter.Frequently, large_iff]
  simp

lemma large_not_dvd {N : ℕ} (h : N ≠ 0) :
    ∀ᶠ q : Primes in cofinite, ¬ q.val ∣ N :=
  large_iff.mpr ⟨N, fun _ hq d => hq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) d)⟩


end OAI.NumberTheory.RankCircuits.XL.Auto
