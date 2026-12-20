module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.RankCircuits.XL.North.Sky

/-! Bud: approximate modularity of an eigensystem of weight two. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open North UpperHalfPlane CongruenceSubgroup

def heard (p : Nat.Primes) (f : ℍ → ℂ) (n : ℕ) : QL p :=
  beam p ((qExpansion 1 f).coeff n)

def Fresh (p : Nat.Primes) (r : ℕ) (t : Nat.Primes → ℤ_[p])
    (a : ℕ → QL p) : Prop :=
  ‖a 1 - 1‖ ≤ (p : ℝ)⁻¹ ^ r ∧
  ∃ B : ℕ, ∀ q : Nat.Primes, B < q.val → ∀ n : ℕ, 0 < n → Rough B n →
    ‖a (q.val * n) + (if q.val ∣ n then (q : QL p) * a (n/q.val) else 0) - t q • a n‖
      ≤ (p : ℝ)⁻¹ ^ r

def Step (p : Nat.Primes) (N r : ℕ) (t : Nat.Primes → ℤ_[p]) : Prop :=
  ∃ f : ModularForm (Gamma0 N) 2, Fresh p r t (heard p f)

def Bud (p : Nat.Primes) (N : ℕ) (t : Nat.Primes → ℤ_[p]) : Prop :=
  ∀ r : ℕ, ∃ e : ℕ, Step p (N * p.val^e) r t

end OAI.NumberTheory.RankCircuits.XL.Classic
