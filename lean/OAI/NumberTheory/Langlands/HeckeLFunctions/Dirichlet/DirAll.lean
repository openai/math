module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.DirL

/-!
# Zeros including imprimitive
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

variable {s : ℂ}

omit [NeZero N] in
theorem extra {p : ℕ} (hp : p.Prime)
    (h : 1 - χ p * (p : ℂ) ^ (-s) = 0) : s.re = 0 := by
  have hi := (sub_eq_zero.mp h).symm
  obtain ⟨a,ha⟩ := MulChar.apply_ne_zero_iff.mp
    (left_ne_zero_of_mul (ne_zero_of_eq_one hi))
  have he := congrArg norm hi
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos,
    Complex.neg_re, ← ha, χ.unit_norm_eq_one, one_mul, show ‖(1 : ℂ)‖ = 1 by simp] at he
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply neg_eq_zero.mp
  exact (Real.strictMono_rpow_of_base_gt_one hpr).injective
    (he.trans (Real.rpow_zero _).symm)

theorem zeros_all
    (h : ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M), (eta ψ).euler.GRH)
    (hs : s ≠ 1 ∨ χ ≠ 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 ∨ (∃ n : ℕ, s = -n ∧ χ (-1) = (-1)^n) ∨ (¬χ.IsPrimitive ∧ s.re = 0) := by
  by_cases hp : χ.IsPrimitive
  · exact (zeros χ hp (h χ) hs hz).imp id Or.inl
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs' : s ≠ 1 ∨ χ.primitiveCharacter ≠ 1 := hs.imp_right fun hn he =>
    hn (χ.changeLevel_primitiveCharacter.symm.trans (by rw [he,map_one]))
  have prod := χ.primitiveCharacter.LFunction_changeLevel χ.conductor_dvd_level hs'.symm
  rw [χ.changeLevel_primitiveCharacter, hz] at prod
  rcases mul_eq_zero.mp prod.symm with hl|he
  · have out := zeros _ χ.primitiveCharacter_isPrimitive (h _) hs' hl
    have parity := χ.primitiveCharacter_apply_of_isCoprime
      (a := -1) (by exact ⟨-1,0,by simp⟩)
    simp only [Int.cast_neg, Int.cast_one] at parity
    rw [parity] at out
    exact out.imp id Or.inl
  · obtain ⟨p,ph,z⟩ := Finset.prod_eq_zero_iff.mp he
    exact .inr (.inr ⟨hp,extra _ (Nat.prime_of_mem_primeFactors ph) z⟩)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
