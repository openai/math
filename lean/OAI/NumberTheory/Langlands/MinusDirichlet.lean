module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Factors
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Dedekind factor as shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex _root_.MeasureTheory Set
open scoped ComplexOrder

open ArithmeticIntersections

def productL (u : ℂ) := riemannZeta u * chi3.LFunction u

open ArithmeticFunction in
private theorem equality {u : ℂ} (hu : 1 < u.re) :
    productL u = LSeries chi3.zetaMul u := by
  have eq := @chi3.apply_eq_toArithmeticFunction_apply
  rw [productL, chi3.LFunction_eq_LSeries hu, DirichletCharacter.zetaMul, ← coe_mul,
    LSeries_convolution', ← LSeries_zeta_eq_riemannZeta hu, LSeries_congr (@eq) u]
  · simp_rw [← natCoe_apply]
  · exact LSeriesSummable_zeta_iff.mpr hu
  · exact (LSeriesSummable_congr _ (@eq)).mp (ZMod.LSeriesSummable_of_one_lt_re chi3 hu)

def delay (n : ℕ) : ℝ := - Real.log n

lemma delay_nonpos (n : ℕ) : delay n ≤ 0 := by
  cases n with
  | zero => simp [delay]
  | succ n => exact neg_nonpos.mpr (Real.log_nonneg (by push_cast; simp))

theorem series :
    ∃ c : ℕ → ℂ, (∀ n, 0 ≤ c n) ∧ ∀ z : ℂ, 1/2 < z.re →
      HasSum (fun n => c n * exp (z * delay n)) (productL (1/2+z)) := by
  have hsq : chi3 ^ 2 = 1 := by
    simpa only [sq, chi3_quadratic.inv] using mul_inv_cancel chi3
  refine ⟨fun n => chi3.zetaMul n * Real.exp (1/2 * delay n), fun n =>
    mul_nonneg (DirichletCharacter.zetaMul_nonneg hsq n) (by positivity), fun z hz => ?_⟩
  have hr : 1 < (1/2+z).re := by rw [add_re]; norm_num; linarith
  rw [equality hr]
  refine (Summable.hasSum (chi3.LSeriesSummable_zetaMul hr)).congr_fun (fun n => ?_)
  by_cases hn : n = 0
  · subst n; simp
  rw [LSeries.term_of_ne_zero hn, mul_assoc, ofReal_exp, ← exp_add,
    cpow_def_of_ne_zero (by exact_mod_cast hn : (n:ℂ) ≠ 0), div_eq_mul_inv _ (exp _), ← exp_neg,
    delay, ofReal_mul, ofReal_neg, ofReal_log (by positivity)]
  push_cast
  ring_nf

theorem productL_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ productL x := by
  obtain ⟨_,c,h⟩ := series
  have ht := h ((x-1/2:ℝ):ℂ) (by rw [ofReal_re]; linarith)
  rw [show (x:ℂ) = 1/2 + ((x-1/2:ℝ):ℂ) by push_cast; ring]
  exact hasSum_le (fun n => mul_nonneg (c n)
    (by rw [← ofReal_mul, ← ofReal_exp]; positivity)) hasSum_zero ht

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
