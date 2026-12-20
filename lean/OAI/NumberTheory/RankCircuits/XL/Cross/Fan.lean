module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal
public import OAI.NumberTheory.RankCircuits.XL.Classic.Tile
public import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open Classic
open Nat (Primes)

/-- A probe of the symbol space and its away-Hecke translates, expressed by
signed quadrant sums at double the frequency. Level parameter `M`, threshold
`B`, residue modulus `N`. -/
structure Page (p : Primes) (t : Primes → ℤ_[p]) (M B N : ℕ) where
  b : ℕ → SymH p t →ₗ[ℤ_[p]] Divs p
  zero : b 0 = 0
  sparse (n : ℕ) : ¬ Rough B n → b n = 0
  hecke (q : Primes) (hq : B < q.val) (n : ℕ) (s : SymH p t) :
    b n (Hec q s) = b (q.val * n) s +
      if q.val ∣ n then q.val • b (n / q.val) s else 0
  weight : (Fin 4 → ℤ) → SymH p t →ₗ[ℤ_[p]] Divs p
  expand (s : SymH p t) (hs : ∀ q : Primes, B < q.val → Sph q s) (n : ℕ) :
    (if 2 ∣ n then b (n / 2) s else 0) =
      ∑ x ∈ tiles n, Classic.sign x • weight x s
  vanish (x : Fin 4 → ℤ) : (∃ i, res N x i = 0) → weight x = 0
  periodic (s : SymH p t) (hs : Fixed (Level.full M) s) {x y : Fin 4 → ℤ}
    (e : res N x = res N y) : weight x s = weight y s
  approx {d : ℕ} {s : SymH p t} (hs : Short p M d s) (ρ : Fin 4 → ZMod N) :
    ∃ f : MvPolynomial (Fin 4) ℚ_[p],
      f.totalDegree ≤ 10 * d ∧
      ((∃ i, ρ i = 0) → f = 0) ∧
      ∀ x : Fin 4 → ℤ, res N x = ρ → ∀ u : ℕ, u ≡ 1 [MOD N] →
        Divs.reduce p (MvPolynomial.eval (fun i => u * (x i : ℚ_[p])) f) = weight x s

class Fan : Prop where
  detect {p : Primes} (hp : 3 ≤ p.val) (M : ℕ) {B : ℕ} (hB : p.val ≤ B) :
    ∃ N : ℕ, N ≠ 0 ∧
      ∀ {t}, Diagnostic p t → ∀ s : SymH p t, s ≠ 0 →
        ∃ P : Page p t M B N, P.b 1 s ≠ 0

end OAI.NumberTheory.RankCircuits.XL.Cross
