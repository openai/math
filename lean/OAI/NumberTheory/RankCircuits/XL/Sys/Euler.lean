module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Bell
public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

/-- A tail eigensystem with Galois trace. -/
structure Plays (V : GRep p) (x : QL p →ₗ[ℤ_[p]] Symb (Divs p)) : Prop where
  odd : 2 < p.val
  irred : V.Irred
  centered (b) : Centered (x b)
  level : ∃ L : Level, L.Good ∧ ∀ b, Fixed L (x b)
  nonzero : x ≠ 0
  hecke : ∀ᶠ q in cofinite, ∀ b, Hec q (x b) = V.trFr q • x b

/-- Constraints at a prime and its powers. The sign `s` at exponent 1
is **minus** the Atkin-Lehner sign. -/
structure Clause (V : GRep p) (x : QL p →ₗ[ℤ_[p]] Symb (Divs p)) (q : Primes) : Prop where
  good : (∀ b, Sph q (x b)) →
    V.Ur q ∧ ∀ b, Hec q (x b) = V.trFr q • x b
  one : (∀ b, New q 1 (x b)) →
    ∀ s : ℤˣ, (∀ b, Wq q 1 • x b = -(s : ℤ) • x b) →
      V.HasInv q ∧ V.trFr q = ((s : ℤ) : ℤ_[p]) * ((q : ℕ) + 1)
  higher (n : ℕ) : 2 ≤ n → (∀ b, New q n (x b)) → ¬ V.HasInv q

class Euler : Prop where
  clause {p : Primes} {V : GRep p} {x} (h : Plays V x)
    (q : Primes) (hq : q ≠ p) : Clause V x q
