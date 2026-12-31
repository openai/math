module

public import OAI.NumberTheory.Langlands.Price.Vertical
import OAI.NumberTheory.Langlands.Price.Compare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Phase transport by pivot circles
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Complex (I)
open scoped Real

variable {C : TriCat.{0}} {P : ℂ → Price C} {J j r : ℝ} {z w : ℂ}

private def arc (r : ℝ) (t : ℝ) : ℂ := -r / (t+I)

private lemma arc_re (r t : ℝ) : (arc r t).re = -r*t / (t^2+1) := by
  simp [arc,Complex.div_re,Complex.normSq_apply,pow_two]

private lemma arc_im (r t : ℝ) : (arc r t).im = r / (t^2+1) := by
  simp [arc,Complex.div_im,Complex.normSq_apply,pow_two,neg_div]

private lemma arc_pos (rp : 0 < r) (t : ℝ) : 0 < (arc r t).im := by rw [arc_im]; positivity

private lemma arc_norm (rp : 0 < r) (t : ℝ) : ‖arc r t‖ ≤ r := by
  rw [arc,norm_div,norm_neg, Complex.norm_real, Real.norm_of_nonneg rp.le]
  exact div_le_self rp.le (by simpa using Complex.im_le_norm ((t:ℂ)+I))

private lemma arc_der (rp : 0 < r) (t : ℝ) : HasDerivAt (arc r) ((arc r t)^2/r) t := by
  have n : (t:ℂ)+I ≠ 0 := fun e => by simpa using congrArg Complex.im e

  have m : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have d := (hasDerivAt_const t (-(r:ℂ))).div (((hasDerivAt_id' t).ofReal_comp).add_const I) n
  unfold arc
  convert d using 1
  · simp; field_simp


private lemma arc_loss (h : Vertical P J) (p : Pivot P r j) (nn : 0 ≤ j) (rp : 0 < r)
    {a b : ℝ} (ab : a ≤ b) :
    (P (arc r a)).UpperLoss (P (arc r b)) j := by
  have c : Continuous (arc r) := continuous_iff_continuousAt.mpr
    (fun t => (arc_der rp t).continuousAt)
  have f : Flight P a b (arc r) (fun t => (arc r t)^2/r) :=
    ⟨ab,fun t _ => h.germ (arc_pos rp t),fun t _ => arc_der rp t, by fun_prop⟩
  refine (f.phase (fun t _ => (Real.hasDerivAt_arctan t).const_mul j)
    (by fun_prop (disch := intros; positivity)) ?_).mono ?_
  · intro t _ v m
    rw [div_mul_eq_mul_div,Complex.div_ofReal_im,div_le_iff₀ rp]
    refine (p (arc_pos rp t) _ rfl (arc_norm rp t) _ m).trans (le_of_eq ?_)
    rw [arc_im, add_comm 1]
    ring
  · rw [div_le_iff₀ Real.pi_pos, ← mul_sub]
    gcongr
    linarith [Real.arctan_lt_pi_div_two b, Real.neg_pi_div_two_lt_arctan a]


namespace Vertical

public lemma arc_bridge (h : Vertical P J) (p : Pivot P r j) (nn : 0 ≤ j)
    (hz : 0 < z.im) (hw : 0 < w.im) {a : ℝ} (ap : 0 < a) (small : 4*a ≤ r)
    (x : z.re ≤ a) (y : -a ≤ w.re) :
    (P z).UpperLoss (P w) (j + J*((z.im+w.im)/a + 32*a/r)) := by
  have rp : 0 < r := by linarith
  let t := r/(4*a)
  have l : 1 ≤ t := (le_div_iff₀ (by positivity)).mpr (by simpa using small)
  have e : t * (4*a) = r := div_mul_cancel₀ _ (by positivity)
  have u : 2*a ≤ r*t / (t^2+1) := by
    rw [le_div_iff₀ (by positivity),← e]
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) l) ap.le]
  have v : (arc r t).im / a ≤ 16*a/r := by
    rw [arc_im,div_div, div_le_div_iff₀ (by positivity) rp]
    rw [← e]
    linarith only [sq_nonneg a]

  have f := h.bridge hz (arc_pos rp (-t)) ap (by rw [arc_re,neg_mul_neg,neg_sq]; linarith)
  have g := h.bridge (arc_pos rp t) hw ap (by rw [arc_re,neg_mul,neg_div]; linarith)
  refine ((f.trans (arc_loss h p nn rp (by linarith : -t ≤ t))).trans g).mono ?_
  have vn : (arc r (-t)).im = (arc r t).im := by rw [arc_im,arc_im,neg_sq]
  rw [vn,add_comm _ j,add_assoc,← mul_add,add_div,add_div,add_div]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  rw [show (32:ℝ) = 2*16 by norm_num, mul_assoc, mul_div_assoc]
  linarith

private lemma global_loss (h : Vertical P J) (hz : 0 < z.im) (hw : 0 < w.im) :
    (P z).UpperLoss (P w) J := by
  refine UpperLoss.limit ?_
  intro j d
  obtain ⟨a,la⟩ := exists_gt (max (max 1 z.re) (max (-w.re) (J*(z.im+w.im+8)/(j-J))))
  simp only [max_lt_iff, div_lt_iff₀ (sub_pos.mpr d)] at la
  obtain ⟨⟨one,x⟩,y,b⟩ := la
  have ap : 0 < a := by linarith
  refine (h.arc_bridge (h.pivot (4*a^2)) h.nonneg hz hw ap (by nlinarith)
    x.le (by linarith)).mono ?_
  rw [show 32*a/(4*a^2) = 8/a by field_simp; ring, ← add_div,
    ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀' ap]
  exact b.le

public lemma disp (h : Vertical P J) (hz : 0 < z.im) (hw : 0 < w.im) :
    (P z).Disp (P w) J :=
  disp_of_low (h.global_loss hz hw) (h.global_loss hw hz)

end Vertical
end OAI.NumberTheory.Langlands.Price
