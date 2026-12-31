module

public import OAI.MeasureTheory.Langlands.ConvolutionOrZero
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.Probability.Langlands.CallConvolution

/-!
# Concentration for finite measures and their convolution powers
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory Set Topology

variable {μ ν : Measure ℝ}

def convPower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => convOrZero (convPower μ n) μ

lemma convPower_succ [SFinite μ] (n : ℕ) : convPower μ (n + 1) = convPower μ n ∗ μ := by
  rw [convPower, convOrZero_eq_conv]

instance [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (convPower μ n) := by
  induction n with
  | zero => unfold convPower; infer_instance
  | succ n ih => rw [convPower_succ]; infer_instance

theorem mass_conv (μ ν : Measure ℝ) [IsFiniteMeasure ν] :
    (μ ∗ ν).real univ = μ.real univ * ν.real univ := by
  simp [Measure.real, Measure.conv, Measure.map_apply measurable_add]
  rw [← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

theorem mass_convPower (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (convPower μ n).real univ = μ.real univ ^ n := by
  induction n with
  | zero => simp [convPower]
  | succ n ih => rw [convPower_succ, mass_conv, ih, pow_succ]

/-- Moment identities for a finite measure; parameters mean and variance. -/
structure Moments (μ : Measure ℝ) (m v : ℝ) : Prop where
  mem : MemLp id 2 μ
  zero : ∫ x, x - m ∂μ = 0
  vard : ∫ x, (x - m)^2 ∂μ = μ.real univ * v

namespace Moments

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {m n v w : ℝ}

theorem exists_of_mean (h : MemLp id 2 μ) (hp : 0 < μ.real univ)
    (he : (∫ x, x ∂μ) = μ.real univ * m) :
    ∃ v, Moments μ m v :=
  ⟨_, h, by
    rw [integral_sub (show Integrable (fun x => x) μ from h.integrable (by norm_num)) (integrable_const _),
      he, integral_const, smul_eq_mul, sub_self],
    (mul_div_cancel₀ _ hp.ne').symm⟩

theorem delta (x : ℝ) : Moments (Measure.dirac x) x 0 :=
  ⟨(memLp_const x).ae_eq (by simp [EventuallyEq]), by simp, by simp⟩

theorem mem_center (h : Moments μ m v) : MemLp (fun x => x - m) 2 μ :=
  h.mem.sub (memLp_const _)

theorem integrable_sq (h : Moments μ m v) :
    Integrable (fun x => (x - m)^2) μ := by
  simp only [sq]
  exact h.mem_center.integrable_mul h.mem_center

theorem conv (h : Moments μ m v) (k : Moments ν n w) :
    Moments (μ ∗ ν) (m + n) (v + w) := by
  have hx := h.mem_center.comp_fst ν
  have hy := k.mem_center.comp_snd μ
  constructor
  · rw [Measure.conv,
      memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_add.aemeasurable]
    exact (h.mem.comp_fst ν).add (k.mem.comp_snd μ)
  · rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    simp_rw [add_sub_add_comm _ _ m n]
    rw [integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num)),
      integral_fun_fst (fun x => x - m), integral_fun_snd (fun y => y - n),
      h.zero, k.zero]
    simp
  · rw [mass_conv, Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    have hsq (x y : ℝ) :
        (x + y - (m + n))^2 = (x - m)^2 + (y - n)^2 + 2 * ((x - m) * (y - n)) := by ring
    have hi : Integrable (fun z : ℝ × ℝ => (z.1 - m) * (z.2 - n)) (μ.prod ν) :=
      hx.integrable_mul hy
    simp_rw [hsq]
    rw [integral_add, integral_add (h.integrable_sq.comp_fst ν) (k.integrable_sq.comp_snd μ),
      integral_const_mul, integral_prod_mul (fun x => x - m) (fun y => y - n),
      integral_fun_fst (fun x => (x-m)^2), integral_fun_snd (fun y => (y-n)^2),
      h.vard, k.vard, h.zero, smul_eq_mul, smul_eq_mul]
    · ring
    · exact (h.integrable_sq.comp_fst ν).add (k.integrable_sq.comp_snd μ)
    · exact hi.const_mul _

theorem power (h : Moments μ m v) (p : ℕ) :
    Moments (convPower μ p) (p * m) (p * v) := by
  induction p with
  | zero => simpa [convPower] using delta 0
  | succ p ih => simpa [convPower_succ, add_mul] using ih.conv h

theorem tail (h : Moments μ m v) {b : ℝ} (hb : 0 < b) (hp : 0 < μ.real univ)
    {S : Set ℝ} (hS : ∀ x ∈ S, b ≤ |x - m|) :
    μ.real S / μ.real univ ≤ v / b^2 := by
  rw [div_le_div_iff₀ hp (by positivity), mul_comm, mul_comm v, ← h.vard]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) h.integrable_sq (b^2))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  exact fun _ hx => sq_le_sq.mpr ((abs_of_pos hb).trans_le (hS _ hx))

/-- Weak law testing *strictly* positive mean. The threshold goes to infinity
faster than the standard deviation, so handles equality as well. -/
theorem test_positive (p : ℕ → Measure ℝ) [∀ k, IsFiniteMeasure (p k)]
    (h : ∀ k, Moments (p k) (4^k * m) (4^k * v)) (hp : ∀ k, 0 < (p k).real univ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => (p k).real (Ioi (3^k + t)) / (p k).real univ)
      atTop (𝓝 (if 0 < m then 1 else 0)) := by
  have hsmall (S : ℕ → Set ℝ) (hS : ∀ᶠ k in atTop, ∀ x ∈ S k, 3^k ≤ |x - 4^k * m|) :
      Tendsto (fun k => (p k).real (S k) / (p k).real univ) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ => (4/(3:ℝ)^2)^k * v) atTop (𝓝 0) :=
      zero_mul v ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num)).mul_const v
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ht0 (Eventually.of_forall fun _ =>
        div_nonneg measureReal_nonneg measureReal_nonneg) (hS.mono fun k hk => ?_)
    rw [div_pow, div_mul_eq_mul_div, pow_right_comm (3:ℝ) 2 k]
    exact (h k).tail (by positivity) (hp k) hk
  split
  · rename_i hm
    have hlo := hsmall (fun k => (Ioi (3^k + t))ᶜ) (by
      have hl : Tendsto (fun k : ℕ => (4/(3:ℝ))^k * m) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hm
      refine (hl.eventually (eventually_ge_atTop (2+t))).mono ?_
      intro k hk x hx
      simp only [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (3:ℝ)^k)] at hk
      have hx' : x ≤ 3^k + t := not_lt.mp hx
      refine le_trans ?_ (neg_le_abs _)
      linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := k)) ht])
    have hg := hlo.const_sub 1
    rw [sub_zero] at hg
    refine hg.congr' (Eventually.of_forall fun k => ?_)
    rw [sub_eq_iff_eq_add, ← add_div, measureReal_add_measureReal_compl measurableSet_Ioi,
      div_self (hp k).ne']
  · rename_i hm
    refine hsmall _ (Eventually.of_forall fun k x hx => le_trans ?_ (le_abs_self _))
    have hx' : 3^k + t < x := hx
    have : 4^k * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hm)
    linarith

end Moments


variable [IsFiniteMeasure μ]

theorem integrable_id_convPower (h : Integrable id μ) (n : ℕ) :
    Integrable id (convPower μ n) := by
  induction n with
  | zero => exact integrable_dirac (by simp)
  | succ _ ih =>
    rw [convPower_succ]
    exact integrable_id_conv ih h

theorem mean_convPower (h : Integrable id μ) (m : ℝ)
    (hm : (∫ x, x ∂μ) = μ.real univ * m) (n : ℕ) :
    (∫ x, x ∂(convPower μ n)) = μ.real univ ^ n * (n * m) := by
  induction n with
  | zero => simp [convPower]
  | succ n ih =>
    rw [convPower_succ, integral_id_conv (integrable_id_convPower h _) h, ih, hm,
      mass_convPower, pow_succ, Nat.cast_succ]
    ring

/-! For concentration in first moment only, use a smooth absolute value.
Its second-order error after adding the next sample is uniformly integrably
small when the smoothing radius is large. -/

private def soft (r x : ℝ) := Real.sqrt (x^2 + r^2)

private def cost (r x : ℝ) := min (x^2 / (2*r)) (2 * |x|)

variable {r : ℝ}

private theorem sq_soft (r x : ℝ) : soft r x ^ 2 = x^2 + r^2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_soft (r x : ℝ) : |x| ≤ soft r x :=
  Real.sqrt_sq_eq_abs x ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg r))

private theorem le_soft (r x : ℝ) : r ≤ soft r x := by
  simpa [soft, add_comm] using (le_abs_self r).trans (abs_soft x r)

private theorem soft_move (r x y : ℝ) : soft r (x+y) ≤ soft r x + |y| := by
  have hxy : x*y ≤ soft r x * |y| := by
    calc x*y ≤ |x*y| := le_abs_self _
         _ ≤ _ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_soft r x) (abs_nonneg _)
  have hx : 0 ≤ soft r x := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (show 0 ≤ soft r (x+y) from Real.sqrt_nonneg _) (by positivity),
    sq_soft, add_sq (soft ..), sq_soft, sq_abs]
  linarith

private theorem soft_bound (hr : 0 < r) (x y : ℝ) :
    soft r (x+y) ≤ soft r x + (x / soft r x)*y + cost r y := by
  have hx := hr.trans_le (le_soft r x)
  rw [← sub_le_iff_le_add']
  apply le_min
  · refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg y) (by positivity : 0 < 2*r)
      (mul_le_mul_of_nonneg_left (le_soft r x) (by norm_num)))
    field_simp
    linarith [sq_soft r x, sq_soft r (x+y), sq_nonneg (soft r (x+y) - soft r x)]
  · have h : |(x / soft r x)*y| ≤ |y| := by
      rw [abs_mul, abs_div, abs_of_pos hx]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hx).mpr (abs_soft r x))
    linarith [(abs_le.mp h).1, soft_move r x y]

private theorem soft_integrable {Ω : Type} [MeasurableSpace Ω] {p : Measure Ω}
    [IsFiniteMeasure p] {f : Ω → ℝ} (h : Integrable f p) (r : ℝ) :
    Integrable (fun x => soft r (f x)) p := by
  have hf := h.aestronglyMeasurable
  refine ((integrable_const (soft r 0)).add h.abs).mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold soft
    fun_prop
  · simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ soft r (f x) from Real.sqrt_nonneg _)]
      using soft_move r 0 (f x)

private theorem abs_cost (hr : 0 < r) (x : ℝ) :
    ‖cost r x‖ ≤ 2 * |x| := by
  rw [Real.norm_eq_abs, cost, abs_of_nonneg (by positivity)]
  exact min_le_right ..

variable (h : Integrable id μ)
include h

private theorem centered_integrable (m : ℝ) : Integrable (fun x => x - m) μ :=
  h.sub (integrable_const _)

private theorem cost_integrable (hr : 0 < r) (m : ℝ) :
    Integrable (fun x => cost r (x - m)) μ :=
  ((centered_integrable h m).abs.const_mul 2).mono'
    (by unfold cost; fun_prop) (Eventually.of_forall fun _ => abs_cost hr _)

private theorem cost_small (m : ℝ) :
    Tendsto (fun r => ∫ x, cost r (x-m) ∂μ) atTop (𝓝 0) := by
  rw [← show (∫ _ : ℝ, (0:ℝ) ∂μ) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence _
    ((eventually_gt_atTop 0).mono fun _ hr => (cost_integrable h hr m).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun _ hr => Eventually.of_forall fun _ => abs_cost hr _)
    ((centered_integrable h m).abs.const_mul 2) (Eventually.of_forall fun x => ?_)
  rw [← min_eq_left (by positivity : 0 ≤ 2 * |x-m|)]
  exact ((tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_div_atTop _).min
    tendsto_const_nhds

variable (m : ℝ) (hm : (∫ x, x ∂μ) = μ.real univ * m)
include hm

private theorem soft_conv (hr : 0 < r) [IsFiniteMeasure ν]
    (k : Integrable id ν) (a : ℝ) :
    (∫ x, soft r (x-(a+m)) ∂(ν ∗ μ)) ≤
      μ.real univ * (∫ x, soft r (x-a) ∂ν) +
        ν.real univ * (∫ x, cost r (x-m) ∂μ) := by
  have hx := centered_integrable k a
  have hy := centered_integrable h m
  have hp : Integrable (fun z => soft r (z.1-a+(z.2-m))) (ν.prod μ) :=
    soft_integrable ((hx.comp_fst μ).add (hy.comp_snd ν)) r
  rw [Measure.conv, integral_map measurable_add.aemeasurable
    (by unfold soft; fun_prop)]
  simp_rw [add_sub_add_comm _ _ a m]
  rw [integral_prod _ hp, ← integral_const_mul, ← smul_eq_mul (a := ν.real _),
    ← integral_const, ← integral_add ((soft_integrable hx r).const_mul _) (integrable_const _)]
  refine integral_mono hp.integral_prod_left
    (((soft_integrable hx r).const_mul _).add (integrable_const _)) fun x => ?_
  have ub := integral_mono
    (soft_integrable ((integrable_const (x-a)).add hy) r)
    (((integrable_const _).add (hy.const_mul _)).add (cost_integrable h hr m))
    (fun _ => soft_bound hr (x-a) _)
  rw [integral_add' ((integrable_const _).add (hy.const_mul _)) (cost_integrable h hr m),
    integral_add' (integrable_const _) (hy.const_mul _), integral_const_mul] at ub
  rw [integral_const,
    integral_sub (show Integrable (fun x => x) μ from h) (integrable_const _),
    hm, integral_const, smul_eq_mul, smul_eq_mul, sub_self, mul_zero, add_zero] at ub
  exact ub

variable (hp : 0 < μ.real univ)
include hp

private theorem soft_power (hr : 0 < r) (n : ℕ) :
    (∫ x, soft r (x-n*m) ∂(convPower μ n)) ≤
      μ.real univ ^ n * (r + n * ((∫ x, cost r (x-m) ∂μ) / μ.real univ)) := by
  induction n with
  | zero => simp [convPower, soft, Real.sqrt_sq hr.le]
  | succ n ih =>
    rw [convPower_succ, Nat.cast_succ, add_one_mul]
    refine (soft_conv h m hm hr (integrable_id_convPower h n) _).trans ?_
    rw [mass_convPower, pow_succ]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih hp.le) _).trans (le_of_eq ?_)
    field_simp
    ring

/-- First-moment concentration for convolution powers of a finite measure. -/
theorem lln_convPower :
    Tendsto (fun n : ℕ => (∫ x, |x-n*m| ∂(convPower μ n)) / (n * μ.real univ ^ n))
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)), ?_⟩
  intro b hb
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop 0).and
    ((cost_small h m).eventually (gt_mem_nhds (mul_pos (half_pos hb) hp)))).exists
  have lt := (div_lt_iff₀ hp).mpr he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r / (b/2))),
    eventually_gt_atTop 0] with n hn hn'
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have hi := centered_integrable (integrable_id_convPower h n) (n*m)
  refine (div_lt_iff₀ (by positivity)).mpr ((integral_mono hi.abs
    (soft_integrable hi r) (fun _ => abs_soft _ _)).trans_lt
      ((soft_power h m hm hp hr n).trans_lt ?_))
  rw [mul_comm _ (_ + _), ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  linarith only [(div_lt_iff₀ (half_pos hb)).mp hn, mul_lt_mul_of_pos_left lt hn'']

end OAI.Probability.Langlands
