module
public import OAI.NumberTheory.RankCircuits.Mist.Tactic

/-! A few trigger rules (casts, norms, variable powers). -/

public section

namespace OAI.NumberTheory.RankCircuits.Mist

open Real (log)

@[mist_rule]
lemma powFacts (x : ℝ) (n : ℕ) :
    (x ^ n = 0 ↔ x = 0 ∧ n ≠ 0) ∧
    (0 ≤ x → 0 ≤ x^n) ∧
    (n = 0 → x^n = 1) ∧
    log (x ^ n) = n * log x :=
  ⟨pow_eq_zero_iff', fun h => pow_nonneg h _, by simp +contextual, Real.log_pow ..⟩

@[mist_rule rhs]
lemma normNonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg _

section Nat

variable (x y : ℕ)

@[mist_rule rhs] lemma nnonneg : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
@[mist_rule] lemma nadd : ((x+y : ℕ):ℝ) = x+y := Nat.cast_add _ _
@[mist_rule] lemma nmul : ((x*y : ℕ):ℝ) = x*y := Nat.cast_mul _ _
@[mist_rule] lemma npow : ((x^y : ℕ):ℝ) = (x:ℝ)^y := Nat.cast_pow _ _

end Nat

section Int

variable (x y : ℤ)

@[mist_rule] lemma inat (n : ℕ) : ((n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _
@[mist_rule] lemma inum (n : ℕ) : ((OfNat.ofNat n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _
@[mist_rule] lemma iadd : ((x+y : ℤ):ℝ) = x+y := Int.cast_add _ _
@[mist_rule] lemma imul : ((x*y : ℤ):ℝ) = x*y := Int.cast_mul _ _
@[mist_rule] lemma ipow (n : ℕ) : ((x^n : ℤ):ℝ) = (x:ℝ)^n := Int.cast_pow _ _
@[mist_rule] lemma ineg : ((-x : ℤ):ℝ) = -(x:ℝ) := Int.cast_neg _
@[mist_rule] lemma isub : ((x-y : ℤ):ℝ) = x-y := Int.cast_sub _ _

end Int

end OAI.NumberTheory.RankCircuits.Mist
