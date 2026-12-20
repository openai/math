module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Actions
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Analytic North

/-- Residual eigenspace being counted. -/
structure Admissible {p : Primes} (U : Subgroup GQ) (N bottom : ℕ)
    (t : Primes → ℤ_[p]) (s : Sect (V p)) : Prop where
  kill : p.val • s = 0
  centered : Centered s
  fixed : Fixed (Level.full N) s
  galois (σ) : σ ∈ U → σ • s = s
  stage (k : KA) : At N (s (ig k))
  eigen (q : Primes) : bottom < q.val → ¬ q.val ∣ N → Hec q s = t q • s

/-- Residual eigenspace multiplicity bound. -/
class Envelope : Prop where
  bound (p : Primes) (U : Subgroup GQ) (hU : IsOpen (U : Set GQ))
      (B : ℕ) (hB : B ≠ 0) (bottom : ℕ) :
    ∃ C : ℕ, ∀ (r : ℕ) (t : Primes → ℤ_[p]) (S : Finset (Sect (V p))),
      (∀ s ∈ S, Admissible U (B*p.val^r) bottom t s) →
      S.card ≤ p.val ^ (C * p.val^r * (r+1)^C)

end OAI.NumberTheory.RankCircuits.XL.GK
