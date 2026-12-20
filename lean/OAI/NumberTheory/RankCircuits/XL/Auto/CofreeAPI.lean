module

public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH

/-!
# Targets: projectivity, traces

Records goals. These goals are for the crossing module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Componentwise normalization. -/
def Level.Normalizes (U V : Level) : Prop :=
  ∀ q, U q ≤ Subgroup.normalizer (V q : Set _)

/-- Conditions on U. -/
structure TameLevel (p : Primes) (U : Level) : Prop where
  good : U.Good
  central : U.Central
  neat : U ≤ Level.neat p

/-- Claims for an odd prime p and diagnostic t. -/
structure CofreeLaws (p : Primes) (t : Primes → ℤ_[p]) : Prop where
  divisible {U : Level} (hu : TameLevel p U) (m : ℕ)
      {x : SymH p t} (hx : Fixed U x) :
      ∃ y, Fixed U y ∧ (p.val ^ m : ℕ) • y = x
  reynolds {U V : Level} (hu : TameLevel p U) (hv : TameLevel p V)
      (le : V ≤ U) (normal : U.Normalizes V)
      {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps U.ka V.ka g) :
      ∃ e : Module.End ℤ_[p] (SymH p t),
        (∀ x, Fixed V (e x)) ∧
        ∀ x, Fixed V x → ∑ i, ig (g i) • e ((ig (g i))⁻¹ • x) = x

  trace_pair {q : Primes} (ne : q ≠ p)
      {U : Level} (hu : TameLevel p U) (u : U q = ⊤)
      (m : ℕ) {x y : SymH p t} (hx : Fixed U x) (hy : Fixed U y)
      (ex : (p.val ^ m : ℕ) • x = 0) (ey : (p.val ^ m : ℕ) • y = 0) :
      ∃ z : SymH p t, Fixed (U.set q (flag q 1)) z ∧ (p.val ^ m : ℕ) • z = 0 ∧
        Lower q 1 z = x ∧ Lower q 1 (Wq q 1 • z) = y
  divisible_new {q : Primes} (ne : q ≠ p)
      {U : Level} (hu : TameLevel p U) (u : U q = flag q 1)
      (m : ℕ) {x : SymH p t} (hx : Fixed U x) (new : New q 1 x) :
      ∃ y, Fixed U y ∧ New q 1 y ∧ (p.val ^ m : ℕ) • y = x
  trace_new {q : Primes} (ne : q ≠ p)
      {U V : Level} (hu : TameLevel p U) (hv : TameLevel p V)
      (le : V ≤ U) (normal : U.Normalizes V)
      (u : U q = flag q 1) (v : V q = flag q 1)
      {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps U.ka V.ka g)
      (m : ℕ) {x : SymH p t} (hx : Fixed U x) (new : New q 1 x)
      (ex : (p.val ^ m : ℕ) • x = 0) :
      ∃ y, Fixed V y ∧ New q 1 y ∧ (p.val ^ m : ℕ) • y = 0 ∧
        ∑ i, ig (g i) • y = x

class Cofree : Prop where
  laws {p : Primes} (odd : Odd p.val) {t} (d : Diagnostic p t) : CofreeLaws p t

lemma CofreeLaws.trace {p t} (h : CofreeLaws p t)
    {U V : Level} (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (normal : U.Normalizes V)
    {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps U.ka V.ka g)
    (m : ℕ) {x : SymH p t} (hx : Fixed U x) (ex : (p.val ^ m : ℕ) • x = 0) :
    ∃ y, Fixed V y ∧ (p.val ^ m : ℕ) • y = 0 ∧ ∑ i, ig (g i) • y = x := by
  obtain ⟨e,he,E⟩ := h.reynolds hu hv le normal r
  have c (i) : (ig (g i))⁻¹ • x = x := by
    rw [← map_inv]
    exact hx.eq_ig (U.ka.inv_mem (r.mem i))
  exact ⟨e x, he x, by rw [← map_nsmul, ex, map_zero],
    by simpa only [c] using E x (hx.mono le)⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
