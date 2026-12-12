module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.BinomialMoments
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.SheetLogarithms
import OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation.TwoFrames
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Polylogarithmic power series on the open disk

Use the convergent series and its derivative in the open disk. Re-centering
the moment sequence in the derivative leaves a single elementary
differential, giving a triangular system for the moments.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open Filter Topology
local notation "τ" => tatePeriod

section

open PeriodRelations.TateSpan
variable (n : ℕ) {z : ℂ}

lemma hasSum_li (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)^n) (li n z) :=
  FrameInterpolation.converges n hz

lemma li_deriv (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (li (n+1)) (li n z / z) z :=
  FrameInterpolation.li_deriv n hz hz0

lemma li_one (hz : ‖z‖ < 1) :
    li 1 z = -Complex.log (1-z) :=
  FrameInterpolation.li_one hz

@[simp] lemma li_at_zero : li n 0 = 0 := by simp [li]

lemma li_zero (hz : ‖z‖ < 1) : li 0 z = z / (1-z) := by
  apply (hasSum_li 0 hz).unique
  simpa [div_eq_mul_inv, pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z

lemma norm_li_term (z : ℂ) (k : ℕ) :
    ‖z^(k+1) / ((k:ℂ)+1)^n‖ ≤ ‖z‖ * ‖z‖^k := by
  rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, pow_succ']
  exact div_le_self (by positivity) (one_le_pow₀ (by simp))

lemma li_tail_general (K) (hz : ‖z‖ < 1) :
    ‖li n z - ∑ k ∈ Finset.range K, z^(k+1) / ((k:ℂ)+1)^n‖ ≤
      ‖z‖^(K+1) / (1-‖z‖) := by
  rw [norm_sub_rev, pow_succ']
  exact norm_sub_le_of_geometric_bound_of_hasSum hz (norm_li_term n z) (hasSum_li n hz) K

lemma li_tail (K) (hz : ‖z‖ ≤ 1/2) :
    ‖li n z - ∑ k ∈ Finset.range K, z^(k+1) / ((k:ℂ)+1)^n‖ ≤ 2 * ‖z‖^(K+1) := by
  refine (li_tail_general n K (by linarith : ‖z‖ < 1)).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by linarith)) (by positivity)

lemma norm_li (hz : ‖z‖ < 1) : ‖li n z‖ ≤ ‖z‖/(1-‖z‖) := by
  simpa using li_tail_general n 0 hz

lemma norm_li_small (hz : ‖z‖ ≤ 1/2) : ‖li n z‖ ≤ 2 * ‖z‖ := by
  simpa using li_tail n 0 hz

lemma li_deriv_at_zero : HasDerivAt (li n) 1 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h (d : ℝ) (hd : 0 < d) : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < d :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [h (1/2) (by positivity), h (c/2) (by positivity)] with z hz hz'
  simp only [li_at_zero, sub_zero, smul_eq_mul, mul_one]
  have : ‖li n z - z‖ ≤ 2 * ‖z‖^2 := by simpa using li_tail n 1 hz.le
  exact this.trans (by rw [sq, ← mul_assoc]; gcongr; linarith)

lemma li_ana (hz : ‖z‖ < 1) : AnalyticAt ℂ (li n) z := by
  have h : {t : ℂ | ‖t‖ < 1} ∈ 𝓝 z :=
    continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds hz)
  cases n with
  | zero =>
    have hne : 1-z ≠ 0 := sub_ne_zero.mpr fun e => by rw [← e] at hz; simp at hz
    exact ((analyticAt_id.div (analyticAt_const.sub analyticAt_id) hne).congr
      (mem_of_superset h fun _ hz => (li_zero hz).symm))
  | succ n =>
    refine DifferentiableOn.analyticAt (fun t ht => ?_) h
    by_cases he : t = 0
    · subst t; exact (li_deriv_at_zero _).differentiableAt.differentiableWithinAt
    exact (li_deriv _ ht he).differentiableAt.differentiableWithinAt

end

lemma centeredMoment_ana {w : ℂ} (hw : ‖spin w‖ < 1) (k) : AnalyticAt ℂ (centeredMoment · k) w :=
  analyticAt_const.mul (((li_ana _ hw).comp (spin_ana _)).div_const)

lemma uncenteredMoment_ana {w : ℂ} (hw : ‖spin w‖ < 1) (k) : AnalyticAt ℂ (uncenteredMoment · k) w := by
  simp_rw [uncenteredMoment, binomialShift_apply]
  have := centeredMoment_ana hw
  fun_prop

lemma centeredMoment_zero {w : ℂ} (hw : ‖spin w‖ < 1) :
    centeredMoment w 0 = -(Complex.log (1 - spin w) / τ) := by
  simp [centeredMoment, li_one hw, neg_div]

private lemma centeredMoment_deriv {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (centeredMoment · k) (k.factorial * (li k (spin w) / τ ^ k)) w := by
  convert! (((li_deriv k hw (spin_ne w)).comp w (spin_deriv w)).div_const
    (τ ^ (k+1))).const_mul (k.factorial : ℂ) using 1
  have h := tatePeriod_ne_zero
  have h' := spin_ne w
  rw [pow_succ]
  field_simp

lemma centeredMoment_deriv_zero {w : ℂ} (hw : ‖spin w‖ < 1) :
    HasDerivAt (centeredMoment · 0) (spin w / (1-spin w)) w := by
  simpa [li_zero hw] using centeredMoment_deriv hw 0

lemma centeredMoment_deriv_succ {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (centeredMoment · (k+1)) (((k:ℂ)+1) * centeredMoment w k) w := by
  simpa [Nat.factorial_succ, centeredMoment, mul_assoc] using centeredMoment_deriv hw (k+1)

private lemma moving_deriv {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (fun t => binomialShift (w-t) (centeredMoment t) k) (0^k * (spin w / (1-spin w))) w := by
  cases k with
  | zero => simpa using centeredMoment_deriv_zero hw
  | succ k =>
    let f (j : ℕ) (t : ℂ) := (k+1).choose j * (w-t)^(k+1-j) * centeredMoment t j
    have hf (j) (hj : j ∈ Finset.range k) : HasDerivAt (f j) 0 w := by
      replace hj := Finset.mem_range.mp hj
      have hp : HasDerivAt (fun t => (w-t)^(k+1-j)) 0 w := by
        simpa [zero_pow (by omega : k+1-j-1 ≠ 0)] using!
          ((hasDerivAt_id' w).const_sub w).pow (k+1-j)
      simpa [f, zero_pow (by omega : k+1-j ≠ 0)] using!
        (hp.const_mul ((k+1).choose j : ℂ)).mul (centeredMoment_deriv hw j)
    have hsum : HasDerivAt (fun t => ∑ j ∈ Finset.range k, f j t) 0 w := by
      simpa using HasDerivAt.fun_sum hf
    have hf' : HasDerivAt (f k) (-(((k:ℂ)+1) * centeredMoment w k)) w := by
      simpa [f, add_mul] using!
        (((hasDerivAt_id' w).const_sub w).const_mul ((k:ℂ)+1)).fun_mul (centeredMoment_deriv hw k)
    have hf'' : HasDerivAt (f (k+1)) (((k:ℂ)+1) * centeredMoment w k) w := by
      simpa [f] using centeredMoment_deriv_succ hw k
    change HasDerivAt (fun t => ∑ j ∈ Finset.range (k+1+1), f j t) _ _
    simpa [Finset.sum_range_succ] using (hsum.fun_add hf').fun_add hf''

/-- Differentiation of an uncentered moment becomes a pure power.
Evaluate the logarithms in a fixed branch. -/
lemma uncenteredMoment_deriv {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (uncenteredMoment · k) ((-w)^k * (spin w / (1-spin w))) w := by
  have he : (uncenteredMoment · k) = fun t => binomialShift (-w) (binomialShift (w-t) (centeredMoment t)) k := by
    funext t
    rw [uncenteredMoment, binomialShift_binomialShift, ← add_sub_assoc, neg_add_cancel, zero_sub]
  rw [he, show (-w)^k = binomialShift (-w) (fun j => 0^j) k by rw [binomialShift_pow, add_zero]]
  simp_rw [binomialShift_apply (-w), Finset.sum_mul]
  exact HasDerivAt.fun_sum fun j _ => by
    rw [mul_assoc _ (0^j)]
    exact (moving_deriv hw j).const_mul _

lemma norm_tau : ‖τ‖ = 2 * Real.pi := by
  simp [tatePeriod]

lemma one_le_norm_tau : 1 ≤ ‖τ‖ := by rw [norm_tau]; linarith [Real.pi_gt_three]

lemma norm_centeredMoment {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    ‖centeredMoment w k‖ ≤ k.factorial * (‖spin w‖ / (1-‖spin w‖)) := by
  rw [centeredMoment, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ one_le_norm_tau)).trans (norm_li _ hw)

lemma norm_binomialShift (x : ℂ) (f : ℕ → ℂ) (n : ℕ) (B : ℝ) (h : ∀ j ≤ n, ‖f j‖ ≤ B) :
    ‖binomialShift x f n‖ ≤ (1 + ‖x‖)^n * B := by
  rw [binomialShift_apply, add_pow, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, one_pow, one_mul,
    mul_comm (‖x‖ ^ _)]
  exact mul_le_mul_of_nonneg_left (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (by positivity)

lemma norm_centeredMoment_outer {w : ℂ} (hw : ‖spin w‖ ≤ 3/4) (k : ℕ) :
    ‖centeredMoment w k‖ ≤ k.factorial * 3 := by
  have hw' : ‖spin w‖ < 1 := hw.trans_lt (by norm_num)
  refine (norm_centeredMoment hw' k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma norm_uncenteredMoment_outer {w : ℂ} (hw : ‖spin w‖ ≤ 3/4) (k : ℕ) :
    ‖uncenteredMoment w k‖ ≤ (1 + ‖w‖)^k * (k.factorial * 3) := by
  rw [← norm_neg w]
  refine norm_binomialShift _ _ _ _ fun j hj => (norm_centeredMoment_outer hw j).trans ?_
  gcongr

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
