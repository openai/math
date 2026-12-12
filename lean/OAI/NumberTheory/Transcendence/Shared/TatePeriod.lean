module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Notation for the Tate period -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence

/-- The Tate period (comparison direction Betti homology to de Rham homology). -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero

@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl

@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]

@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

end OAI.NumberTheory.Transcendence
