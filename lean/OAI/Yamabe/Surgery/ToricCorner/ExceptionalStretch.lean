module

public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalProfile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-!
# Stretching over moving pins

In a pin where the transverse width varies, our calibration is sensitive to one
torsion component (type (1,2)). Slow adjustment of pin widths alone is not
enough: if deepening X to width L, the y-pin must increase by comparable depth,
i.e., traverse an interval of comparable logarithmic length. We increase the metric
along the other direction, making N12 smaller.

Over positive transverse momentum y we pin x with width s=s(y). We increase the
dy² coefficient from 1/y² to k²/y² where k²=1+d b(x/s) and d=d log s/d log y ≥0 is
the speed and b is a bonus supported near the pin. For Kähler angles v, we use
v=V_s(x)+log y *unmodified*, so our weight grows with k. The dangerous
torsion component is governed by the curl of the U matrix. Measured
in the stretched geometry this is

    P² = [ d(2j+z j') / (k j) ]² + [ d b' / (√j k²) ]²

where z=x/s. Taking b huge on compact sets makes the first term uniformly small;
the support may be chosen wide enough to make |b'| arbitrarily small compared
to √j, making the second term small too. There are no d' terms.

All constants fixed here are universal: they are chosen before any other scale.
-/

public section
noncomputable section

namespace Yamabe.Surgery.ToricCorner.ExceptionalProfile

open scoped ContDiff

structure WeightBounds (K : ℝ) (b : ℝ → ℝ) : Prop where
  one_le : 1 ≤ K
  nonneg (z : ℝ) : 0 ≤ b z
  smooth : ContDiff ℝ ∞ b
  even (z : ℝ) : b (-z) = b z
  tail {z : ℝ} : K ≤ |z| → b z = 0
  cost_le (z d : ℝ) : 0 ≤ d → d ≤ 6 →
    (d * (2 * j z + z * deriv j z)) ^ 2 / ((1 + d * b z) * j z ^ 2) +
    (d * deriv b z) ^ 2 / (j z * (1 + d * b z)^2) ≤ (1/10000000)^2

open intervalIntegral

private def soft (z : ℝ) : ℝ := ∫ t in 0..z, Real.smoothTransition t

private theorem soft_der (z : ℝ) : HasDerivAt soft (Real.smoothTransition z) z :=
  integral_hasDerivAt_right (Real.smoothTransition.continuous.intervalIntegrable ..)
    Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuousAt

private theorem soft_smooth : ContDiff ℝ ∞ soft := by
  rw [contDiff_infty_iff_deriv,
    show deriv soft = Real.smoothTransition from funext fun z => (soft_der z).deriv]
  exact ⟨fun z => (soft_der z).differentiableAt, Real.smoothTransition.contDiff⟩

private theorem soft_zero {z : ℝ} (hz : z ≤ 0) : soft z = 0 := by
  have h : Set.EqOn Real.smoothTransition (fun _ => 0) (Set.uIcc 0 z) := by
    rw [Set.uIcc_of_ge hz]
    exact fun _ ht => Real.smoothTransition.zero_of_nonpos ht.2
  rw [soft, intervalIntegral.integral_congr h, integral_zero]

private theorem soft_pos (z : ℝ) : 0 ≤ soft z := by
  rcases le_total z 0 with hz|hz
  · exact le_of_eq (soft_zero hz).symm
  exact integral_nonneg hz (fun z _ => Real.smoothTransition.nonneg z)

private theorem soft_lower (z : ℝ) : z-1 ≤ soft z := by
  rcases le_total z 1 with hz|hz
  · exact (sub_nonpos.mpr hz).trans (soft_pos z)
  have h : Set.EqOn Real.smoothTransition (fun _ => 1) (Set.uIcc 1 z) := by
    rw [Set.uIcc_of_le hz]
    exact fun _ ht => Real.smoothTransition.one_of_one_le ht.1
  have I := integral_add_adjacent_intervals
    (Real.smoothTransition.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (Real.smoothTransition.continuous.intervalIntegrable 1 z)
  rw [integral_congr h, integral_const, smul_eq_mul, mul_one] at I
  change soft 1 + (z-1) = soft z at I
  linarith [soft_pos 1]

-- Target torsion bound η0. Bonus grows at most η/6 per pin-distance.
private abbrev η : ℝ := 1/20000000

private def b (C z : ℝ) : ℝ := soft (C - v z * (η/240))

private theorem cost_der (C z : ℝ) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 6) :
    (d * deriv (b C) z)^2 / (j z * (1 + d * b C z)^2) ≤ η^2 := by
  have hj := j_pos z
  have h : 1 ≤ 1 + d * b C z := le_add_of_nonneg_right (mul_nonneg hd (soft_pos _))
  rw [div_le_iff₀ (mul_pos hj (pow_pos (zero_lt_one.trans_le h) _))]
  set t := Real.smoothTransition (C - v z * (η/240))
  have e : deriv (b C) z = t * -(z*j z * (η/240)) :=
    ((soft_der _).comp z (((v_hasDerivAt z).mul_const _).const_sub C)).deriv
  have ht : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht' : t ≤ 1 := Real.smoothTransition.le_one _
  rw [e]
  calc (d * (t * -(z * j z * (η/240))))^2 =
          d^2 * t^2 * (z * j z)^2 * (η/240)^2 := by ring
       _ ≤ 6^2 * 1^2 * (1600 * j z) * (η/240)^2 := by
         have := dz_norm z
         gcongr
       _ = η^2 * (j z * 1^2) := by ring
       _ ≤ _ := by gcongr

private def stretchCost (z : ℝ) : ℝ :=
  6 * (2*j z + z * deriv j z)^2 / (η^2 * j z ^ 2)

private theorem stretchCost_continuous : Continuous stretchCost := by
  have hj := j_contDiff.continuous
  have hd := (contDiff_infty_iff_deriv.mp j_contDiff).2.continuous
  unfold stretchCost
  fun_prop (disch := intro z; have := j_pos z; unfold η; positivity)

private theorem cost_direct (C z : ℝ) (hc : stretchCost z ≤ b C z)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 6) :
    (d * (2*j z + z * deriv j z)) ^ 2 / ((1 + d*b C z) * j z^2) ≤ η^2 := by
  have hj := j_pos z
  have hb : 0 ≤ b C z := soft_pos _
  have he : 0 < η := by unfold η; norm_num
  rw [stretchCost, div_le_iff₀ (by positivity)] at hc
  rw [div_le_iff₀ (by positivity)]
  calc (d * (2*j z + z * deriv j z))^2 = d * (d * (2*j z + z * deriv j z)^2) := by ring
       _ ≤ d * (6 * (2*j z + z * deriv j z)^2) := by gcongr
       _ ≤ d * (b C z * (η^2 * j z^2)) := mul_le_mul_of_nonneg_left hc hd
       _ = η^2 * (d * b C z * j z^2) := by ring
       _ ≤ _ := by
         gcongr
         exact le_add_of_nonneg_left zero_le_one

theorem stretchWeight_exists : ∃ K b, WeightBounds K b := by
  let g (z : ℝ) := stretchCost z + v z * (η/240) + 1
  have hg : Continuous g :=
    (stretchCost_continuous.add (v_contDiff.continuous.mul continuous_const)).add continuous_const
  obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hg.continuousOn
  have major (z : ℝ) : stretchCost z ≤ b (g p) z := by
    rcases le_or_gt |z| 1 with hz|hz
    · refine le_trans ?_ (soft_lower _)
      have : stretchCost z + v z * (η/240) + 1 ≤ g p := h (abs_le.mp hz)
      linarith
    · rw [stretchCost, pinchedProfile_static_tail hz]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      exact soft_pos _
  refine ⟨max 1 (Real.exp (g p / (η/240))), b (g p), ?_⟩
  exact {
    one_le := le_max_left ..
    nonneg := fun z => soft_pos _
    smooth := soft_smooth.comp (contDiff_const.sub (v_contDiff.mul contDiff_const))
    even := fun z => by rw [b, b, v_neg]
    tail := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp hz
      apply soft_zero
      rw [v_tail h₁, ← Real.log_abs, sub_nonpos, ← div_le_iff₀
          (by unfold η; norm_num : 0 < η/240)]
      exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le h₁)).mpr h₂
    cost_le := by
      intro z d hd hd'
      refine (add_le_add (cost_direct _ z (major z) d hd hd') (cost_der _ z d hd hd')).trans ?_
      unfold η
      norm_num
  }

def cut : ℝ := stretchWeight_exists.choose

def stretchWeight : ℝ → ℝ := stretchWeight_exists.choose_spec.choose

theorem stretchWeight_bounds : WeightBounds cut stretchWeight :=
    stretchWeight_exists.choose_spec.choose_spec

/-- Stretch factor k². -/
@[expose] def stretchFactor (s d x : ℝ) : ℝ := 1 + d * stretchWeight (x/s)

theorem cut_one : 1 ≤ cut := stretchWeight_bounds.one_le

theorem stretchFactor_zero (s x : ℝ) : stretchFactor s 0 x = 1 := by simp [stretchFactor]

theorem stretchFactor_tail {s x : ℝ} (hs : 0 < s) (d : ℝ) (hx : cut*s ≤ |x|) :
    stretchFactor s d x = 1 := by
  rw [stretchFactor, stretchWeight_bounds.tail, mul_zero, add_zero]
  rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
  exact hx

theorem stretchFactor_neg (s d x : ℝ) : stretchFactor s d (-x) = stretchFactor s d x := by
  rw [stretchFactor, stretchFactor, neg_div, stretchWeight_bounds.even]

theorem stretchFactor_contDiffAt {s d x : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => stretchFactor p.1 p.2.1 p.2.2) (s,d,x) := by
  unfold stretchFactor
  have hb := stretchWeight_bounds.smooth
  fun_prop (disch := exact hs.ne')

end Yamabe.Surgery.ToricCorner.ExceptionalProfile

end

end

end OAI
