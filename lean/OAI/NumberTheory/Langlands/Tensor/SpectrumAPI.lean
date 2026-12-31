module

public import OAI.NumberTheory.Langlands.Tensor.Rules
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology

/-!
# Spectrum and asymptotic comparison — interface

Fixed finite nonempty list of sites. Compare in the normalization
with any prescribed positive width of the whole list.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Normalized ordinary spectrum, using logs throughout. -/
def spectrum (X K : Type) [Finite X] [Nonempty X] [Field K] (w : ℝ) : Set (Price X K) :=
  {p | p.Law .trivial ∧ p 2 = ↑(w * Real.log 2)}

class SpectrumAPI : Prop where
  /-- The ordinary preorder satisfies the rules. -/
  ordinary_rules : ∀ {K} [Field K], Comparisons.Rules (Ordinary (K := K))
  /-- Law implies ordinary monotonicity on each list. -/
  respects_ordinary : ∀ {X K} [Field K] {p : Price X K},
    p.Law .trivial → p.Respects Ordinary
  isCompact_spectrum : ∀ (X K) [Finite X] [Nonempty X] [Field K] (w),
    IsCompact (spectrum X K w)
  /-- Nonstrict comparison. -/
  compare_asymptotic : ∀ {X K} [Finite X] [Nonempty X] [Field K] {R : Comparisons K},
    R.Rules → ∀ {w}, 0 < w → ∀ {x y : Test X K}, y ≠ 0 →
    (∀ p ∈ spectrum X K w, p.Respects R → p x ≤ p y) →
      ∀ ε : ℝ, 0 < ε → ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Real.log m ≤ n * ε ∧
        R (x ^ n) ((m : Test X K) * y ^ n)
  /-- Strict comparison gives bounded multiplicity for all powers. -/
  compare_strict : ∀ {X K} [Finite X] [Nonempty X] [Field K] {R : Comparisons K},
    R.Rules → ∀ {w}, 0 < w → ∀ {x y : Test X K}, y ≠ 0 →
    (∀ p ∈ spectrum X K w, p.Respects R → p x < p y) →
      ∃ m : ℕ, ∀ n : ℕ, R (x ^ n) ((m : Test X K) * y ^ n)
  /-- Approximate continuous functions by rational linear combinations
  of evaluations. Products give this common-denominator formulation. -/
  approximate : ∀ {X K} [Finite X] [Nonempty X] [Field K] {w}, 0 < w →
    ∀ {ι : Type} [Finite ι] (f : ι → spectrum X K w → ℝ), (∀ i, Continuous (f i)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (C : Test X K) (D : ι → Test X K),
        0 < m ∧ C ≠ 0 ∧ (∀ i, D i ≠ 0) ∧ ∀ i (p : Price X K) (hp : p ∈ spectrum X K w),
          |((p (D i)).unbotD 0 - (p C).unbotD 0) / m - f i ⟨p,hp⟩| < ε

alias Comparisons.Rules.compare_asymptotic := SpectrumAPI.compare_asymptotic
alias Comparisons.Rules.compare_strict := SpectrumAPI.compare_strict
alias Price.Law.respects_ordinary := SpectrumAPI.respects_ordinary

variable [SpectrumAPI] {X K : Type} [Finite X] [Nonempty X] [Field K]
  {w : ℝ} {x y : Test X K}

theorem Comparisons.Rules.compare {R : Comparisons K}
    (hR : R.Rules) (hs : R.Saturated) (hw : 0 < w) (hy : y ≠ 0)
    (h : ∀ p ∈ spectrum X K w, p.Respects R → p x ≤ p y) : R x y :=
  hs hy (hR.compare_asymptotic hw hy h)

theorem ordinary_strict (hw : 0 < w) (hy : y ≠ 0)
    (h : ∀ p ∈ spectrum X K w, p x < p y) :
    ∃ m : ℕ, ∀ n : ℕ, Test.Restricts .trivial ((m : Test X K) * y ^ n) (x ^ n) :=
  SpectrumAPI.ordinary_rules.compare_strict hw hy (fun p hp _ => h p hp)

end OAI.NumberTheory.Langlands.Tensor
