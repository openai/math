module

public import OAI.NumberTheory.Langlands.PNT.Rate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Tail costs, elementary antiderivatives. -/

public section

namespace OAI.NumberTheory.Langlands.PNT.Rate
open Real Set

variable {a b c : ℝ}

private lemma std_tail (hab : a ≤ b) (ha : 0 ≤ a) (hc : 0 < c) :
    (∫ x in a..b, std.decay c x) ≤ (4/c^2) * std.decay (c/2) a := by
  let F (x : ℝ) := (-2/c^2) * ((c * √x + 1) * exp (-c * √x))
  have hcont : Continuous F := by unfold F; fun_prop
  have hderiv (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (std.decay c x) x := by
    have hx' := ha.trans_lt hx.1
    have hs := hasDerivAt_sqrt hx'.ne'
    have hd := (((hs.const_mul c).add_const 1).mul
      (hs.const_mul (-c)).exp).const_mul (-2/c^2)
    unfold F
    convert! hd using 1
    simp only [decay_std]
    have : √x ≠ 0 := by positivity
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn hderiv
    ((std.continuous c).intervalIntegrable ..)]
  have hb : F b ≤ 0 := by
    unfold F
    rw [neg_div, neg_mul, neg_nonpos]
    positivity
  calc
    F b - F a ≤ 0 - F a := sub_le_sub_right hb _
    _ = 2/c^2 * ((c * √a + 1) * exp (-c * √a)) := by unfold F; ring
    _ ≤ 2/c^2 * ((2 * exp (c/2 * √a)) * exp (-c * √a)) := by
      gcongr
      linarith only [add_one_le_exp (c/2 * √a)]
    _ = _ := by
      rw [mul_assoc (2:ℝ), ← exp_add, decay_std,
        show c/2 * √a + -c * √a = -(c/2) * √a by ring]
      ring

private lemma sharp_tail (hab : a ≤ b) (ha : 0 ≤ a) (c : ℝ) :
    (∫ x in a..b, sharp.decay c x) ≤ 26 * sharp.decay (c/2) a := by
  let F (x : ℝ) := -(exp (-x/2) * (2*x^2 + 12*x + 26))
  have hderiv (x : ℝ) : HasDerivAt F (sharp.decay c x) x := by
    have h := hasDerivAt_id' x
    have hp := (((h.pow 2).const_mul 2).add (h.const_mul 12)).add_const 26
    have hd := ((h.neg.div_const 2).exp.mul hp).neg
    convert! hd using 1
    simp only [decay_sharp, Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((sharp.continuous c).intervalIntegrable ..)]
  have hb : F b ≤ 0 := by
    have := ha.trans hab
    unfold F
    rw [neg_nonpos]
    positivity
  calc
    F b - F a ≤ 0 - F a := sub_le_sub_right hb _
    _ = exp (-a/2) * (2*a^2 + 12*a + 26) := by unfold F; ring
    _ ≤ exp (-a/2) * (26*(1+a)^2) := by
      gcongr
      nlinarith only [ha, sq_nonneg a]
    _ = _ := by rw [decay_sharp]; ring

lemma tail (r : Rate) (hab : a ≤ b) (ha : 0 ≤ a) (hc : 0 < c) :
    (∫ x in a..b, r.decay c x) ≤ (26 + 4/c^2) * r.decay (c/2) a := by
  cases r
  · exact (std_tail hab ha hc).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (std.nonneg _ _))
  · exact (sharp_tail hab ha c).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sharp.nonneg _ _))

lemma decay_mono_bound (r : Rate) (hab : a ≤ b) (ha : 0 ≤ a) (hc : 0 < c) :
    r.decay c b ≤ 64 * r.decay (c/2) a := by
  have hba := sub_nonneg.mpr hab
  calc
    _ = r.decay c ((b-a)+a) := by rw [sub_add_cancel]
    _ ≤ _ := (r.add hba ha hc).trans
      (mul_le_mul_of_nonneg_right (r.bounded (by positivity) hba) (r.nonneg _ _))

end OAI.NumberTheory.Langlands.PNT.Rate
