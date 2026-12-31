module

public import OAI.NumberTheory.Langlands.Normal.Gaussian
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# Gaussian calls relative to rare events

The key inequality controls a Gaussian call in units of a Gaussian
tail, using an exponential tangent. No restriction on how unlikely
that event is; in particular this applies to arbitrarily fast
auxiliary winds in pole projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Probability.Langlands

open MeasureTheory ProbabilityTheory Real Normal

def price (s b : ℝ) : ℝ := callPayoff (gaussianReal 0 (s^2).toNNReal) b

lemma price_zero (b : ℝ) : price 0 b = max (-b) 0 := by simp [price, callPayoff]

lemma price_eq {s : ℝ} (hs : 0 < s) (b : ℝ) : price s b = s * call (b/s) := by
  simpa [price, callPayoff, mul_div_cancel₀ _ hs.ne'] using gaussian_sq_call hs.le (b/s)

lemma tail_anti : Antitone tail :=
  antitone_of_deriv_nonpos (fun x => (tail_deriv x).differentiableAt) fun x => by
    rw [(tail_deriv x).deriv]
    exact neg_nonpos.mpr (density_pos x).le

lemma ratio_anti : Antitone (fun x => tail x * exp (x^2/2)) := by
  have h (x : ℝ) :
      HasDerivAt (fun y => tail y * exp (y^2/2)) (-call x * exp (x^2/2)) x := by
    convert! (tail_deriv x).mul ((((hasDerivAt_id' x).pow 2).div_const 2).exp) using 1
    simp [call]
    ring
  exact antitone_of_deriv_nonpos (fun x => (h x).differentiableAt) fun x => by
    rw [(h x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (call_pos x).le) (exp_pos _).le

lemma price_tangent {s k A r b : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hA : 0 ≤ A)
    (h : r^2/2 * s^2 - r*b ≤ -(k^2)/2 - A) :
    price s b ≤ 2/r * exp (-A) * tail k := by
  have tk := tail_pos k
  rcases hs.eq_or_lt with rfl|hs
  · have : 0 ≤ b := nonneg_of_mul_nonneg_right (by nlinarith) hr
    rw [price_zero, max_eq_right (by linarith)]
    positivity
  rw [price_eq hs]
  set z := b/s
  have e : b = s*z := (mul_div_cancel₀ b hs.ne').symm
  rw [e] at h
  have hrs := mul_pos hr hs
  have h1 : r*s ≤ 2*z := le_of_mul_le_mul_left (by nlinarith) hrs
  have hz : 0 < z := by linarith
  have h2 : k^2/2 + A ≤ z^2/2 := by linarith [sq_nonneg (z-r*s)]
  have hk : k ≤ z := by nlinarith
  have ht : tail z ≤ exp (-A) * tail k := by
    apply le_of_mul_le_mul_right _ (exp_pos (z^2/2))
    refine (ratio_anti hk).trans ?_
    rw [mul_comm (exp (-A)), mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) tk.le
  calc
    _ ≤ s * (tail z / z) := mul_le_mul_of_nonneg_left (call_le_tail hz) hs.le
    _ = s / z * tail z := by ring
    _ ≤ 2/r * (exp (-A) * tail k) :=
      mul_le_mul ((div_le_div_iff₀ hz hr).mpr (by linarith)) ht (tail_pos z).le (by positivity)
    _ = _ := by ring

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
