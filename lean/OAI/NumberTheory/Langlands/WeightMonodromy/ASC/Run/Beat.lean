module

public import OAI.NumberTheory.Langlands.PNT.ThetaIntegral.ThetaIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oscillatory integrated theta

Small PNT input for rectangle areas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open MeasureTheory Real PNT Set

def theta (t : ℝ) : ℝ := primes.theta (fun _ => 1) (exp t)

theorem theta_eq (t) : theta t = ∑ p ∈ primes.through (exp t), primes.L p := by
  simp only [theta, Size.theta, smul_eq_mul, mul_one]

theorem theta_mono : Monotone theta := by
  intro x y h
  rw [theta_eq, theta_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (primes.through_mono (exp_le_exp.mpr h)) (by intros; exact (primes.L_pos _).le)

/-- Integrated theta bound with a fixed constant C. -/
structure Beat (C : ℝ) : Prop where
  pos : 0 < C
  bounds : ∀ T : ℝ, 0 ≤ T → |(∫ t in (0 : ℝ)..T, theta t) - exp T| ≤ C*exp (T/2)

theorem beat [ThetaIntegral] : ∃ C, Beat C := by
  obtain ⟨C,h,e⟩ := ThetaIntegral.bound
  exact ⟨C,h,e⟩

variable {C T a b c : ℝ}

private theorem piece (h : Beat C) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    |(∫ t in a..b, theta t - exp t)| ≤ 2*C*exp (T/2) := by
  have bound {x} (hx : 0 ≤ x) (hx' : x ≤ T) :
      |(∫ t in (0 : ℝ)..x, theta t) - exp x| ≤ C*exp (T/2) :=
    (h.bounds x hx).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by gcongr)) h.pos.le)
  rw [intervalIntegral.integral_sub theta_mono.intervalIntegrable
    (continuous_exp.intervalIntegrable _ _), integral_exp,
    ← intervalIntegral.integral_interval_sub_left (a := 0)
      theta_mono.intervalIntegrable theta_mono.intervalIntegrable]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (bound ha (hab.trans hb)),
    abs_le.mp (bound (ha.trans hab) hb)]

/-- Cheap upper bound. -/
theorem Beat.upper (h : Beat C) (ht : 0 ≤ T) :
    theta (T+1) ≤ ((2*C + 1)*exp 2) * exp T := by
  calc
    _ = ∫ _ in T+1..T+2, theta (T+1) := by simp; ring
    _ ≤ ∫ t in T+1..T+2, theta t :=
      intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const theta_mono.intervalIntegrable (fun x hx => theta_mono hx.1)
    _ ≤ 2*C*exp ((T+2)/2) + exp (T+2) := by
      have bd := (abs_le.mp (piece h (a := T+1) (b := T+2)
        (by linarith) (by linarith) le_rfl)).2
      rw [intervalIntegral.integral_sub theta_mono.intervalIntegrable
        (continuous_exp.intervalIntegrable _ _), integral_exp] at bd
      linarith only [bd, exp_pos (T+1)]
    _ ≤ _ := by
      rw [mul_assoc (2*C+1), ← exp_add, add_comm 2 T, add_mul, one_mul]
      gcongr
      · positivity [h.pos]
      · linarith

private theorem weighted {f : ℝ → ℝ} {D : ℝ} (hab : a ≤ b) (hb : exp b ≤ 3)
    (hf : IntegrableOn f (Ioc a b))
    (h : ∀ u ∈ Icc a b, |∫ x in Ioc u b, f x| ≤ D) :
    |∫ x in Ioc a b, exp x * f x| ≤ 3*D := by
  let μ := volume.restrict (Ioc (0 : ℝ) 3)
  let ν := volume.restrict (Ioc a b)
  let g r x := if r < exp x then f x else 0
  have hi : Integrable (Function.uncurry g) (μ.prod ν) :=
    ((show Integrable f ν from hf).comp_snd μ).indicator
      (measurableSet_lt measurable_fst (measurable_snd.exp))
  have e : (∫ r, ∫ x, g r x ∂ν ∂μ) = ∫ x in Ioc a b, exp x * f x := by
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have le : exp x ≤ 3 := (exp_le_exp.mpr hx.2).trans hb
    have w : Iio (exp x) ∩ Ioc 0 3 = Ioo 0 (exp x) := by
      ext; exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans le⟩⟩
    change (∫ r, (Iio (exp x)).indicator (fun _ => f x) r ∂μ) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      w, setIntegral_const]
    simp [Real.volume_real_Ioo, (exp_pos x).le]
  rw [← e, show 3*D = ∫ _r, D ∂μ by norm_num [μ]]
  refine (abs_integral_le_integral_abs ..).trans ?_
  apply integral_mono_ae hi.integral_prod_left.abs (integrable_const D)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have s : MeasurableSet {x | r < exp x} := measurableSet_lt measurable_const measurable_id.exp
  let u := min b (max (log r) a)
  have w : {x | r < exp x} ∩ Ioc a b = Ioc u b := by
    ext x
    by_cases h : x ≤ b <;> simp [u, h, not_lt.mpr, ← log_lt_iff_lt_exp hr.1]
  change |∫ x, ({x | r < exp x}).indicator f x ∂ν| ≤ _
  rw [integral_indicator s, Measure.restrict_restrict s, w]
  exact h _ ⟨le_min hab (le_max_right _ _), min_le_left _ _⟩

private theorem theta_shift (c : ℝ) :
    IntervalIntegrable (fun x => theta (c-x)) volume a b :=
  Antitone.intervalIntegrable (fun _ _ h => theta_mono (sub_le_sub_left h _))

theorem theta_int (a b c : ℝ) : IntegrableOn (fun x => exp x * theta (c-x)) (Ioc a b) :=
  ((theta_shift c).continuousOn_mul continuous_exp.continuousOn).1

/-- Uniform weighted integral estimate. -/
theorem Beat.window (h : Beat C) (hab : a ≤ b) (hb : exp b ≤ 3)
    (lo : b ≤ c) (hi : c-a ≤ T) :
    |(∫ x in Ioc a b, exp x * theta (c-x)) - (b-a)*exp c| ≤ 3*(2*C*exp (T/2)) := by
  have d : (b-a)*exp c = ∫ _x in Ioc a b, exp c := by simp [volume_real_Ioc, hab]
  rw [d, ← integral_sub (theta_int a b c) (integrable_const _)]
  have e (x) : exp x * theta (c-x) - exp c =
      exp x * (theta (c-x) - exp (c-x)) := by rw [mul_sub, ← exp_add]; simp
  simp_rw [e]
  exact weighted hab hb ((theta_shift c).1.sub
    (show Continuous (fun x => exp (c-x)) by fun_prop).integrableOn_Ioc) fun u hu => by
      rw [← intervalIntegral.integral_of_le hu.2,
        intervalIntegral.integral_comp_sub_left (fun y => theta y - exp y)]
      exact piece h (sub_nonneg.mpr lo) (sub_le_sub_left hu.2 _)
        ((sub_le_sub_left hu.1 _).trans hi)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
