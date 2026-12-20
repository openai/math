module

public import OAI.NumberTheory.RankCircuits.Momentum.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Defect CDF from Jacobi theta sums

A consequence of both expansions: the difference between homogeneous
radial tails and radial tails of momentum (at unit temperature) is the
tail of a *probability* measure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

def c (n : ℕ) : ℝ := π * ((n:ℝ) + 1) ^ 2
def f (x : ℝ) (n : ℕ) : ℝ := exp (-(c n * x^2))
def T (x : ℝ) : ℝ := ∑' n, f x n
def D (x : ℝ) : ℝ := x⁻¹ - 2 * T x

variable {x : ℝ}

lemma three_le_c (n : ℕ) : 3 ≤ c n := by
  unfold c
  exact (pi_gt_three.le.trans <| le_mul_of_one_le_right pi_pos.le
    (one_le_pow₀ (by simp)))

lemma f_nonneg (x : ℝ) (n) : 0 ≤ f x n := (exp_pos _).le

lemma T_nonneg (x : ℝ) : 0 ≤ T x := tsum_nonneg (f_nonneg x)

lemma sum_f (hx : 0 < x) : HasSum (f x) (T x) := by
  suffices h : Summable (f x) from h.hasSum
  have h : exp (-(x^2)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  refine (summable_geometric_of_lt_one (exp_pos _).le h).of_nonneg_of_le (f_nonneg x) ?_
  intro n
  rw [f, ← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
  calc (n:ℝ) ≤ (n + 1 : ℝ)^2 := by nlinarith
    _ ≤ c n := le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three])

lemma T_cont (hx : 0 < x) : ContinuousAt T x := by
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  refine ContinuousOn.continuousAt (continuousOn_tsum (f := fun n x => f x n)
    (by intro n; unfold f; fun_prop) (sum_f hy).summable ?_) (Ici_mem_nhds hyx)
  intro n z hyz
  rw [Real.norm_of_nonneg (f_nonneg ..), f, f, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz _) (by linarith [three_le_c n])

lemma D_cont (hx : 0 < x) : ContinuousAt D x :=
  (continuousAt_id.inv₀ hx.ne').sub (continuousAt_const.mul (T_cont hx))

private lemma sum_ℤ (hx : 0 < x) :
    ∑' n : ℤ, exp (-π * x^2 * (n:ℝ)^2) = 1 + 2 * T x := by
  rw [two_mul, ← add_assoc]
  refine (HasSum.of_nat_of_neg_add_one ?_ ?_).tsum_eq
  · apply (hasSum_nat_add_iff' 1).mp
    simp
    convert! sum_f hx using 1
    ext n; unfold f c; ring_nf
  · push_cast
    convert! sum_f hx using 1
    ext n; unfold f c; ring_nf

lemma D_dual (hx : 0 < x) : D x = 1 - 2 * x⁻¹ * T x⁻¹ := by
  have h := tsum_exp_neg_mul_int_sq (show 0 < x^2 by positivity)
  rw [← sqrt_eq_rpow, sqrt_sq hx.le, show -π / x^2 = -π * x⁻¹^2 by ring,
    sum_ℤ hx, sum_ℤ (by positivity), one_div] at h
  unfold D
  linear_combination -h

private lemma deriv_f (x : ℝ) (n) : HasDerivAt (fun t => f t n) (-(2*c n*x*f x n)) x := by
  unfold f
  convert! (((hasDerivAt_pow 2 x).const_mul (c n)).neg.exp) using 1
  push_cast; simp only [Pi.neg_apply]; ring

private lemma anti_dual (n) : AntitoneOn (fun x => x * f x n) (Ici (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold f; fun_prop) (by unfold f; fun_prop)
  intro x hx
  rw [((hasDerivAt_id' x).fun_mul (deriv_f x n)).deriv]
  have hx2 : 1/2 ≤ x := interior_subset hx
  have h : 1 ≤ 2*c n*x^2 := by
    calc (1:ℝ) ≤ 2*3*(1/2)^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [three_le_c n]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (f_nonneg x n)]

private lemma D_small : AntitoneOn D (Ioc 0 2) := by
  intro x hx y hy h
  rw [D_dual hx.1, D_dual hy.1, mul_assoc, mul_assoc]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine hasSum_le (fun n => anti_dual n ?_ ?_ (inv_anti₀ hx.1 h))
    ((sum_f (inv_pos.mpr hx.1)).mul_left _) ((sum_f (inv_pos.mpr hy.1)).mul_left _)
  · rw [mem_Ici, one_div]; exact inv_anti₀ hy.1 hy.2
  · rw [mem_Ici, one_div]; exact inv_anti₀ hx.1 hx.2

private def w (n : ℕ) : ℝ := (1/2) ^ (n + 1)
private lemma sum_w : HasSum w 1 := by
  unfold w
  simp_rw [pow_succ]
  convert! (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
    using 1
  norm_num

private lemma exp_lower {y : ℝ} (hy : 0 ≤ y) : 2*y ≤ exp y := by
  calc 2*y ≤ exp 1 * exp (y-1) :=
          mul_le_mul (by linarith [add_one_le_exp 1]) (by linarith [add_one_le_exp (y-1)])
            hy (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma f_large (hx : 2 ≤ x) (n) :
    4 * x * (c n * x^2) * f x n ≤ exp (-x) * w n := by
  have xp : 0 < x := by linarith
  set A := c n * x^2
  have hA : 2 * (2*x + (n:ℝ) + 2) ≤ A := by
    unfold A c
    calc _ ≤ 6 * x * ((n:ℝ)+1) := by nlinarith [show (0:ℝ) ≤ n by positivity]
      _ = 3 * ((n:ℝ)+1) * (2*x) := by ring
      _ ≤ _ := by
        gcongr
        · exact pi_gt_three.le
        · nlinarith
        · nlinarith
  have Ap : 0 ≤ A := by linarith [show (0:ℝ) ≤ n by positivity]
  have h4 : 4 * x ≤ exp (1+x) := by
    rw [exp_add]
    nlinarith [exp_lower xp.le, exp_lower (by norm_num : (0:ℝ) ≤ 1)]
  calc 4 * x * A * exp (-A)
      ≤ exp (1+x) * exp (A/2) * exp (-A) := by
        gcongr
        linarith [exp_lower (by positivity : 0 ≤ A/2)]
    _ ≤ exp (-x) * exp (((n+1:ℕ):ℝ)*(-1)) := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        push_cast; linarith
    _ ≤ _ := by
        rw [exp_nat_mul, w]
        gcongr
        rw [exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])

private lemma anti_w (n) : AntitoneOn (fun x => x⁻¹ * w n - 2 * f x n) (Ici 2) := by
  have d (x : ℝ) (hx : x ∈ Ici 2) :=
    ((hasDerivAt_inv (show x ≠ 0 by linarith [mem_Ici.mp hx])).mul_const (w n)).fun_sub
      ((deriv_f x n).const_mul 2)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx2 : 2 ≤ x := interior_subset hx
  have xp : 0 < x := by linarith
  have h := (f_large hx2 n).trans (mul_le_of_le_one_left
    (show 0 ≤ w n by unfold w; positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr xp.le)))
  field_simp
  linarith only [h]

private lemma D_large : AntitoneOn D (Ici 2) := by
  have sum {x} (hx : x ∈ Ici 2) : HasSum (fun n => x⁻¹ * w n - 2 * f x n) (D x) := by
    simpa [D] using (sum_w.mul_left x⁻¹).sub
      ((sum_f (show 0 < x by linarith [mem_Ici.mp hx])).mul_left 2)
  exact fun _ hx _ hy h => hasSum_le (fun n => anti_w n hx hy h) (sum hy) (sum hx)

lemma D_anti : AntitoneOn D (Ioi 0) := by
  intro x hx y hy h
  rcases le_total 2 x with hx2 | hx2
  · exact D_large hx2 (hx2.trans h) h
  rcases le_total y 2 with hy2 | hy2
  · exact D_small ⟨hx,hx2⟩ ⟨hy,hy2⟩ h
  exact (D_large (show 2 ∈ Ici (2:ℝ) by simp) hy2 hy2).trans
    (D_small ⟨hx,hx2⟩ ⟨by norm_num,le_rfl⟩ hx2)

lemma T_large (hx : 2 ≤ x) : 2 * x * T x ≤ exp (-x) := by
  have xp : 0 < x := by linarith
  conv => rhs; rw [← mul_one (exp (-x))]
  refine hasSum_le ?_ ((sum_f xp).mul_left _) (sum_w.mul_left _)
  intro n
  apply le_trans _ (f_large hx n)
  apply mul_le_mul_of_nonneg_right _ (f_nonneg ..)
  have h : 1 ≤ c n * x^2 := one_le_mul_of_one_le_of_one_le
    (by linarith [three_le_c n]) (by nlinarith)
  nlinarith

lemma D_le_one (hx : 0 < x) : D x ≤ 1 := by
  rw [D_dual hx]
  exact sub_le_self _ (mul_nonneg (by positivity) (T_nonneg _))

lemma D_error (hx : 0 < x) (hx2 : 2 ≤ x⁻¹) :
    1 - D x ≤ exp (-x⁻¹) := by
  rw [D_dual hx, sub_sub_cancel]
  exact T_large hx2

lemma D_atTop : Tendsto D atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    unfold D
    rw [sub_nonneg, ← one_div, le_div_iff₀ (show 0 < x by linarith)]
    linarith [T_large hx, exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
  · exact Eventually.of_forall fun x => sub_le_self _ (mul_nonneg (by norm_num) (T_nonneg _))

lemma D_atZero : Tendsto D (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (2:ℝ))]
      with x hx hx2 using sub_le_comm.mp (D_error hx hx2)
  · filter_upwards [self_mem_nhdsWithin] with x hx using D_le_one hx

end Theta
end OAI.NumberTheory.RankCircuits.Momentum
