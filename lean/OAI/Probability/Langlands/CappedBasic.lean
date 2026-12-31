module

public import OAI.Probability.Langlands.Capped
public import OAI.Probability.Langlands.Call
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod

/-!
# API for capped laws

Finite measures on the real line with bounded upper support (no lower
integrability). Calls, secants, convolutions and the heat formula.
-/

public section

noncomputable section

namespace OAI.Probability.Langlands

open _root_.MeasureTheory Filter Set Real
open scoped Topology

variable {μ ν : Measure ℝ} {a b c d : ℝ}

theorem ioi_eq_zero_iff : μ (Ioi a) = 0 ↔ ∀ᵐ x ∂μ, x ≤ a := by
  simp [ae_iff, Ioi]

namespace Capped

theorem zero : Capped 0 :=
  ⟨by infer_instance, 0, rfl⟩

theorem ae_cap (h : Capped μ) : ∃ c, ∀ᵐ x ∂μ, x ≤ c := by
  simpa only [ioi_eq_zero_iff] using h.cap

theorem integrable {f : ℝ → ℝ} (h : Capped μ) (hf : Monotone f) (hn : ∀ x, 0 ≤ f x) :
    Integrable f μ := by
  obtain ⟨z,hz⟩ := h.ae_cap
  have := h.finite
  apply (integrable_const (f z)).mono' hf.measurable.aestronglyMeasurable
  filter_upwards [hz] with x hx
  simpa only [norm_of_nonneg (hn x)] using hf hx

theorem hinge (h : Capped μ) (a : ℝ) :
    Integrable (fun x => max (x-a) 0) μ :=
  h.integrable (fun _ _ hxy => max_le_max (by gcongr) le_rfl) (fun _ => le_max_right ..)

theorem secants (h : Capped μ) : CallSecants μ (callPayoff μ) := by
  have := h.finite
  exact .of_sub_eq fun a b => (integral_sub (h.hinge a) (h.hinge b)).symm

theorem continuous (h : Capped μ) : Continuous (callPayoff μ) := by
  have := h.finite
  exact h.secants.continuous

theorem call_eq_zero (h : Capped μ) : callPayoff μ a = 0 ↔ μ (Ioi a) = 0 := by
  rw [callPayoff, integral_eq_zero_iff_of_nonneg (f := fun x => max (x-a) 0)
    (fun x => le_max_right ..) (h.hinge a),
    ioi_eq_zero_iff]
  simp [EventuallyEq]

theorem ext (h : Capped μ) (k : Capped ν) (he : ∀ a, callPayoff μ a = callPayoff ν a) :
    μ = ν := by
  have := h.finite
  have := k.finite
  exact h.secants.measure_unique (by rw [funext he]; exact k.secants)

theorem interval (h : Capped μ) (hab : a ≤ b) :
    callPayoff μ a - callPayoff μ b ≤ μ.real univ * (b - a) := by
  have := h.finite
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (measureReal_mono (subset_univ (Ioi a))) (sub_nonneg.mpr hab))
  rcases hab.eq_or_lt with rfl|h'
  · simp
  · linarith [(h.secants h').1]

theorem tail_call (h : Capped μ) (hab : a ≤ b) :
    μ.real (Ioi b) * (b - a) ≤ callPayoff μ a := by
  rcases hab.eq_or_lt with rfl|h'
  · simpa using callPayoff_nonneg μ a
  · linarith [(h.secants h').2, callPayoff_nonneg μ b]

end Capped

theorem cap_conv [SFinite μ] [SFinite ν] (ha : μ (Ioi a) = 0) (hb : ν (Ioi b) = 0) :
    (μ ∗ ν) (Ioi (a + b)) = 0 := by
  rw [ioi_eq_zero_iff] at *
  rw [Measure.conv, ae_map_iff (by fun_prop) measurableSet_Iic]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hb] with z h k
  exact add_le_add h k

theorem Capped.conv (h : Capped μ) (k : Capped ν) : Capped (μ ∗ ν) := by
  have := h.finite
  have := k.finite
  obtain ⟨a,ha⟩ := h.cap
  obtain ⟨b,hb⟩ := k.cap
  exact ⟨by infer_instance, a + b, cap_conv ha hb⟩

theorem Capped.conv_zero_atom (h : Capped μ) (k : Capped ν) (a : ℝ) :
    ν.real {0} * callPayoff μ a ≤ callPayoff (μ ∗ ν) a := by
  have := h.finite
  have := k.finite
  rw [measureReal_def, ← callPayoff_smul_measure, Measure.conv_comm]
  refine integral_mono_measure ?_ (.of_forall fun x => le_max_right ..) ((k.conv h).hinge a)
  have e : ν.restrict {0} ∗ μ = ν {0} • μ := by
    rw [Measure.restrict_singleton, Measure.conv_smul_left, Measure.dirac_zero_conv]
  rw [← e]
  exact Measure.map_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) (by fun_prop)

theorem thermalZ_nonneg : 0 ≤ thermalZ μ d := integral_nonneg fun _ => (exp_pos _).le

theorem thermalZ_conv [SFinite μ] [SFinite ν] :
    thermalZ (μ ∗ ν) d = thermalZ μ d * thermalZ ν d := by
  unfold thermalZ
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_div, exp_add]
  exact integral_prod_mul (fun x => exp (x/d)) (fun x => exp (x/d))

theorem thermalZ_dirac : thermalZ (Measure.dirac a) d = exp (a/d) := by
  simp [thermalZ]

theorem lt_thermal_pos (hd : 0 < d) :
    ↑a < thermal μ d ↔ exp (a/d) < thermalZ μ d := by
  rw [thermal, ite_eq_right hd.ne']
  split
  next he => simp [he, not_lt.mpr (exp_pos _).le]
  next he =>
    rw [WithBot.coe_lt_coe, mul_comm, ← div_lt_iff₀ hd,
      lt_log_iff_exp_lt (thermalZ_nonneg.lt_of_ne (Ne.symm he))]

theorem le_thermal_pos (hd : 0 < d) :
    ↑a ≤ thermal μ d ↔ exp (a/d) ≤ thermalZ μ d := by
  rw [thermal, ite_eq_right hd.ne']
  split
  next he => simp [he, not_le.mpr (exp_pos _)]
  next he =>
    rw [WithBot.coe_le_coe, mul_comm, ← div_le_iff₀ hd,
      le_log_iff_exp_le (thermalZ_nonneg.lt_of_ne (Ne.symm he))]

theorem Capped.lt_thermal_zero (h : Capped μ) :
    ↑a < thermal μ 0 ↔ 0 < callPayoff μ a := by
  rw [thermal, ite_eq_left rfl]
  obtain ⟨z, hz⟩ := h.cap
  have upper (x y : ℝ) (hx : callPayoff μ x = 0) (hy : 0 < callPayoff μ y) : y ≤ x :=
    le_of_not_gt fun hyx => hy.not_ge ((h.secants.antitone hyx.le).trans_eq hx)
  constructor
  · contrapose!
    intro hn
    refine csSup_le' ?_
    rintro _ ⟨y,hy,rfl⟩
    exact WithBot.coe_le_coe.mpr (upper _ _ (hn.antisymm (callPayoff_nonneg ..)) hy)
  · intro ha
    obtain ⟨b,hb,hab⟩ := ((h.continuous.continuousWithinAt (s := Ioi a)).eventually
      (lt_mem_nhds ha) |>.and self_mem_nhdsWithin).exists
    refine (WithBot.coe_lt_coe.mpr hab).trans_le (le_csSup ?_ ⟨b,hb,rfl⟩)
    refine ⟨↑z, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact WithBot.coe_le_coe.mpr (upper _ _ (h.call_eq_zero.mpr hz) hy)

namespace Capped

theorem thermal_zero_le (h : Capped μ) :
    thermal μ 0 ≤ ↑a ↔ μ (Ioi a) = 0 := by
  rw [← not_lt, h.lt_thermal_zero, not_lt,
    ← h.call_eq_zero]
  exact ⟨fun h => h.antisymm (callPayoff_nonneg ..), Eq.le⟩

theorem thermalIntegrable (h : Capped μ) (hd : 0 < d) :
    Integrable (fun x => exp (x/d)) μ :=
  h.integrable (fun _ _ hx => by gcongr) (fun x => (exp_pos _).le)

theorem thermalZ_le (h : Capped μ) (hd : 0 < d) (ha : μ (Ioi a) = 0) :
    thermalZ μ d ≤ μ.real univ * exp (a/d) := by
  have := h.finite
  rw [← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (h.thermalIntegrable hd) (integrable_const _) ?_
  filter_upwards [ioi_eq_zero_iff.mp ha] with x hx
  change exp (x/d) ≤ exp (a/d)
  gcongr

theorem exp_call_le (h : Capped μ) (hd : 0 < d) (a : ℝ) :
    exp (a/d) * callPayoff μ a ≤ d * thermalZ μ d := by
  rw [callPayoff, thermalZ, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono ((h.hinge a).const_mul _) ((h.thermalIntegrable hd).const_mul _)
  intro x
  dsimp
  have hx : max (x-a) 0 ≤ exp (x/d - a/d) * d := by
    refine max_le ((div_le_iff₀ hd).mp ?_) (by positivity)
    rw [sub_div]
    linarith [add_one_le_exp (x/d - a/d)]
  refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, add_sub_cancel, mul_comm]

/-- One direction of Laplace's principle, quantitative via the call itself. -/
theorem lt_pos_of_lt_zero (h : Capped μ) (hd : 0 < d) (had : d < callPayoff μ a) :
    ↑a < thermal μ d := by
  rw [lt_thermal_pos hd]
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [mul_comm d]
  exact (mul_lt_mul_of_pos_left had (exp_pos _)).trans_le (h.exp_call_le hd a)

/-- Laplace's principle, other direction. -/
theorem le_zero_of_le_pos (h : Capped μ) (r : ℝ)
    (hr : ∀ d, 0 < d → ↑(a + d*r) ≤ thermal μ d) :
    ↑a ≤ thermal μ 0 := by
  by_contra! ha
  obtain ⟨x,hx,hxa⟩ := exists_between ha
  lift x to ℝ using (bot_le.trans_lt hx).ne'
  have hall (d) (hd : 0 < d) : a - x ≤ (μ.real univ - r) * d := by
    have h1 := ((le_thermal_pos hd).mp (hr d hd)).trans
      (h.thermalZ_le hd (h.thermal_zero_le.mp hx.le))
    rw [← div_le_iff₀ (exp_pos _), ← exp_sub, ← sub_div] at h1
    have h2 : (a + d*r - x) / d ≤ μ.real univ := by
      linarith [add_one_le_exp ((a + d*r - x) / d)]
    linarith [(div_le_iff₀ hd).mp h2]
  have h0 := ge_of_tendsto ((tendsto_const_nhds.mul tendsto_id).mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))) (eventually_nhdsWithin_of_forall hall)
  linarith [WithBot.coe_lt_coe.mp hxa]

end Capped

end OAI.Probability.Langlands
