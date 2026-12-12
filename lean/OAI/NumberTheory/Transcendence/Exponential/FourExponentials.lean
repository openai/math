module

public import Mathlib
public import OAI.NumberTheory.Transcendence.MixedTate.FourSpec
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-! # Four exponentials over the rational and algebraic numbers -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- The four exponentials theorem and its algebraic-coefficient logarithm form. -/
theorem four_exponentials :
    (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
      ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))) ∧
    (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ̄ x → LinearIndependent ℚ̄ y →
      ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄})) :=
  MixedTate.FourExponentials.assembled

/-- The algebraic-coefficient logarithm form of the four exponentials conjecture. -/
theorem four_exponentials_logarithm (x y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ̄ x) (hy : LinearIndependent ℚ̄ y) :
    ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄}) :=
  four_exponentials.2 x y hx hy

/-- The four exponentials conjecture over ℚ. -/
theorem four_exponentials_conjecture (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j)) :=
  four_exponentials.1 x y h1 h2

/-- For irrational `t`, at least one of `2 ^ t` and `3 ^ t` is transcendental. -/
theorem two_pow_three_pow_transcendental (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  let p : Fin 2 → Nat.Primes := ![⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩]
  have hp : Function.Injective p := by
    intro i j hij
    have he := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [p] at he
  have hx : LinearIndependent ℚ (primeLog ∘ p) :=
    linearIndependent_tatePeriod_primeLog.comp (some ∘ p) (Option.some_injective _ |>.comp hp)
  have hy : LinearIndependent ℚ ![(t : ℂ), 1] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
    intro q hq
    change q • (1 : ℂ) = (t : ℂ) at hq
    apply h
    refine ⟨q, Complex.ofReal_injective ?_⟩
    simpa [Rat.smul_def] using hq
  obtain ⟨i, j, hij⟩ := four_exponentials_conjecture _ _ hx hy
  fin_cases j
  · change Transcendental ℚ (Complex.exp (primeLog (p i) * (t : ℂ))) at hij
    have ht : Transcendental ℚ (((p i).val : ℝ) ^ t) := by
      apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
      change Transcendental ℚ ((((p i).val : ℝ) ^ t : ℝ) : ℂ)
      rw [Real.rpow_def_of_pos (by exact_mod_cast (p i).prop.pos), Complex.ofReal_exp,
        Complex.ofReal_mul]
      exact hij
    fin_cases i
    · left
      simpa [p] using ht
    · right
      simpa [p] using ht
  · change Transcendental ℚ (Complex.exp (primeLog (p i) * 1)) at hij
    rw [mul_one, exp_primeLog] at hij
    exact (hij (isAlgebraic_natCast _)).elim

end OAI.NumberTheory.Transcendence.Exponential
