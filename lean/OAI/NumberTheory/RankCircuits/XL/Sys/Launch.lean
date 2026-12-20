module

public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Gal Filter

/-- Conditions to launch from an approximately modular seed at this level. -/
structure Launch {p : Primes} (seed goal : GRep p) (N : ℕ) : Prop where
  prime : p.val = 3 ∨ p.val = 5
  same : seed.bar = goal.bar
  adequate : goal.Adequate
  mild : goal.Mild
  good : ∀ᶠ q in cofinite, goal.Ur q
  level : 0 < N
  good_bound : ∀ q ≠ p, seed.Ur q → N.factorization q.val = 0
  inv_bound : p.val = 5 → ∀ q ≠ p, seed.HasInv q → N.factorization q.val ≤ 1
  finite : p.val = 3 → ∀ q ≠ p, seed.FiniteAt q
  tame_bound : p.val = 3 → ∀ q ≠ p, seed.Tame q → N.factorization q.val ≤ 2

lemma Launch.three_le {p : Primes} {seed goal : GRep p} {N}
    (h : Launch seed goal N) : 3 ≤ p.val := by
  have := h.prime
  omega
