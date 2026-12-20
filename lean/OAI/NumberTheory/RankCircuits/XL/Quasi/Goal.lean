module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open PowerSeries

def intSeries (a : ℕ → ℤ) : PowerSeries ℂ := mk (fun n => ↑(a n))

lemma coeff_intSeries (a : ℕ → ℤ) (n : ℕ) : coeff n (intSeries a) = ↑(a n) :=
  coeff_mk _ _

/-- Polynomial growth, rough support, weight two Hecke recurrence. -/
structure RoughHecke (B : ℕ) (a : ℕ → ℤ) : Prop where
  two_le : 2 ≤ B
  one : a 1 = 1
  support (n : ℕ) (p : Nat.Primes) : p.val ∣ n → p.val ≤ B → a n = 0
  growth : ∃ C : ℕ, ∀ n : ℕ, |a n| ≤ ((n:ℤ)+1)^C
  hecke (p : Nat.Primes) (hp : B < p.val) (n : ℕ) :
    a (p.val * n) =
      a p.val * a n - if p.val ∣ n then (p.val : ℤ) * a (n / p.val) else 0

/-- Approximate `u^2 • f` mod `p^r` by quasimodular forms of weights `≤ d`
times the corresponding powers of `u`, for `u` in a fixed progression.
Here `v` is an extension of the `p`-adic norm. -/
def ApproxAt (p : Nat.Primes) (v : AbsoluteValue ℂ ℝ) (N D r d : ℕ)
    (f : PowerSeries ℂ) : Prop :=
  ∃ Q : ℕ → PowerSeries ℂ, (∀ w, Q w ∈ qm N w) ∧
    ∀ u : ℕ, 0 < u → u ≡ 1 [MOD D] → ∀ n,
      v (coeff n ((u:ℂ)^2 • f - ∑ w ∈ Finset.range (d+1), (u:ℂ)^w • Q w))
        ≤ (p.val:ℝ)⁻¹^r

/-- Fixed substitution `q↦q^L`, fixed level `N`, progression modulus `D`,
and weight cost linear in precision. -/
def Approx (p : Nat.Primes) (v : AbsoluteValue ℂ ℝ) (a : ℕ → ℤ) : Prop :=
  ∃ (L : ℕ) (hL : L ≠ 0), ∃ N D C : ℕ, 0 < N ∧ 0 < D ∧
    ∀ r : ℕ, 0 < r → ApproxAt p v N D r (C*r) (expand L hL (intSeries a))

/-- Modularity criterion. Interface for XL Classic. -/
class Criterion : Prop where
  modular {p : Nat.Primes} {v : AbsoluteValue ℂ ℝ} {B : ℕ} {a : ℕ → ℤ}
    (hv : IsNonarchimedean v)
    (hp : v p.val = (p.val:ℝ)⁻¹)
    (h : RoughHecke B a) (ha : Approx p v a) :
    ∃ N : ℕ, 0 < N ∧ intSeries a ∈ hol N 2

end OAI.NumberTheory.RankCircuits.XL.Quasi
