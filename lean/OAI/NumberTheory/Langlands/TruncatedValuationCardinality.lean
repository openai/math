module

public import OAI.NumberTheory.Langlands.Uniformizer
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Cardinality of a truncated valuation ring
-/

public section

namespace OAI.NumberTheory.Langlands.integers

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma span_singleton_eq {x : integers K} {n : ℕ} (hx : ord K x = n) :
    Ideal.span {x} = maximalIdeal (integers K) ^ n := by
  ext y
  rw [Ideal.mem_span_singleton, dvd_iff, mem_maximalIdeal_pow, hx]

variable (K)

lemma span_uniformizer :
    Ideal.span {uniformizerInt K} = maximalIdeal (integers K) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _ |>.mp
    (uniformizerInt_irreducible K)).symm

lemma card_quotient_pow (n : ℕ) :
    Nat.card (integers K ⧸ maximalIdeal (integers K) ^ n) = resCard K ^ n :=
  cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)

lemma finite_quotient_pow (n : ℕ) :
    Finite (integers K ⧸ maximalIdeal (integers K) ^ n) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_quotient_pow]
    exact pow_ne_zero _ (zero_lt_one.trans (one_lt_resCard K)).ne')

variable {K}

lemma card_quotient_span {x : integers K} {n : ℕ} (hx : ord K x = n) :
    Nat.card (integers K ⧸ Ideal.span {x}) = resCard K ^ n := by
  rw [span_singleton_eq hx, card_quotient_pow]

end OAI.NumberTheory.Langlands.integers
