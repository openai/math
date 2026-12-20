module

public import OAI.NumberTheory.RankCircuits.Momentum.Laplace
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Halfspace masses of momentum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {x : E} {a t : ℝ}

omit [FiniteDimensional ℝ E] in
lemma measurableSet_halfspace (x : E) (a : ℝ) :
    MeasurableSet {z | a < ⟪x,z⟫} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma radius_halfspace (hx : x ≠ 0) (ha : 0 < a) (ht : 0 < t) (n) :
    blend E (intervalLaw.map (radius t n)) {z | a < ⟪x,z⟫} =
      ENNReal.ofReal (1/2 * exp (-(a/(t*‖x‖))) ^ (n+1)) := by
  have hsub : {z | a < ⟪x,z⟫} ⊆ {0}ᶜ := by
    rintro z (hz : a < ⟪x,z⟫) (h : z = 0)
    rw [h, inner_zero_right] at hz
    exact ha.not_gt hz
  rw [blend_map E _ (by fun_prop), Measure.restrict_apply (measurableSet_halfspace ..),
    inter_eq_self_of_subset_left hsub,
    Measure.map_apply (by fun_prop) (measurableSet_halfspace ..)]
  have he : radius t n = fun u => t / (n+1:ℝ) * rayleigh u := by
    ext u; rw [radius]; ring
  rw [he]
  convert! congrArg (fun μ : Measure ℝ => μ (Ioi a)) (rayleigh_laplace x (t / (n+1:ℝ))) using 1
  · rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]; rfl
  · rw [laplace_tail ha (by positivity), ← exp_nat_mul]
    congr 3
    push_cast; field_simp

lemma blend_sum (μ : ℕ → Measure ℝ) [∀ n, SFinite (μ n)] :
    blend E (Measure.sum μ) = Measure.sum fun n => blend E (μ n) := by
  unfold blend
  rw [Measure.prod_sum_right, Measure.map_sum (by fun_prop),
    Measure.restrict_sum _ (measurableSet_singleton _).compl]

lemma ν_halfspace (x : E) (ha : 0 < a) (ht : 0 < t) :
    ν E t {z | a < ⟪x,z⟫} =
      ENNReal.ofReal (exp (-(a/(t*‖x‖))) / (t * (1 - exp (-(a/(t*‖x‖)))))) := by
  by_cases hx : x = 0
  · simp [hx,ha.not_gt]
  rw [ν, radialLaw_eq, blend_smul, blend_sum, Measure.smul_apply,
    Measure.sum_apply _ (measurableSet_halfspace ..), smul_eq_mul]
  simp_rw [radius_halfspace hx ha ht, pow_succ]
  set q := exp (-(a/(t*‖x‖)))
  have qp : 0 < q := exp_pos _
  have q1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h := ((hasSum_geometric_of_lt_one qp.le q1).mul_right q).mul_left (1/2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) h.summable, h.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma exp_bounds {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    let q := exp (-(a/(t*b)))
    0 ≤ q / (t * (1-q)) ∧ q / (t * (1-q)) ≤ b / a ∧ b / a ≤ q / (t * (1-q)) + t⁻¹ := by
  intro q
  have qp : 0 < q := exp_pos _
  have h1 : 0 < 1 - q :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  refine ⟨by positivity, ?_, ?_⟩
  · have h : a/(t*b) + 1 ≤ q⁻¹ := by
      unfold q
      rw [exp_neg, inv_inv]
      exact add_one_le_exp _
    field_simp at h ⊢
    linarith
  · have h : -(a/(t*b)) + 1 ≤ q := add_one_le_exp _
    field_simp at h ⊢
    linarith

lemma Λ_halfspace (x : E) (ha : 0 < a) :
    Λ E {z | a < ⟪x,z⟫} = ENNReal.ofReal (‖x‖ / a) := by
  by_cases hx : x = 0
  · simp [hx,ha.not_gt]
  apply le_antisymm <;>
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_ <;>
    let t := (ε:ℝ)⁻¹ <;>
    have ht : 0 < t := by unfold t; positivity
  all_goals
    obtain ⟨hp,hl,hr⟩ := exp_bounds ha (norm_pos_iff.mpr hx) ht
    have eq : (ε:ℝ≥0∞) = ENNReal.ofReal t⁻¹ := by simp [t]
    rw [eq]
  · rw [Λ_eq E ht, Measure.add_apply, ν_halfspace x ha ht]
    exact add_le_add (ENNReal.ofReal_le_ofReal hl)
      ((measure_mono (subset_univ _)).trans (defect_univ_le ..))
  · apply le_trans (ENNReal.ofReal_le_ofReal hr)
    rw [ENNReal.ofReal_add hp (by positivity), ← ν_halfspace x ha ht]
    exact add_le_add (ν_le_Λ E t _) le_rfl

private lemma log_formula {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    let q := fun u => exp (-((u+a)/(t*b)))
    (∫⁻ u in Ioi 0, ENNReal.ofReal (q u / (t * (1-q u)))) =
      ENNReal.ofReal (0 - b * log (1 - q 0)) := by
  intro q
  let g := fun u => b * log (1 - q u)
  let g' := fun u => q u / (t * (1 - q u))
  have hd (u) (hu : u ∈ Ici 0) : HasDerivAt g (g' u) u := by
    have h : 0 < 1 - q u := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
      (div_pos (add_pos_of_nonneg_of_pos hu ha) (mul_pos ht hb))))
    convert! ((((((hasDerivAt_id' u).add_const a).div_const (t*b)).neg.exp.const_sub 1).log
      h.ne').const_mul b) using 1
    change g' u = b * (- (q u * -(1/(t*b))) / (1 - q u))
    unfold g'
    field_simp
  have hp (u) (hu : u ∈ Ioi 0) : 0 ≤ g' u := (exp_bounds (add_pos hu ha) hb ht).1
  have hg : Tendsto g atTop (𝓝 0) := by
    have hq : Tendsto q atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right _ a tendsto_id).atTop_div_const (mul_pos ht hb))
    simpa [g] using (((tendsto_const_nhds (x := 1)).sub hq).log (by norm_num)).const_mul b
  change (∫⁻ u in Ioi 0, ENNReal.ofReal (g' u)) = ENNReal.ofReal (0 - g 0)
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hg, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hg)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hp u hu

lemma lintegral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (max 0 (⟪x,z⟫ - a)) ∂ν E t) =
      ENNReal.ofReal (‖x‖ * -log (1 - exp (-(a / (t*‖x‖))))) := by
  by_cases hx : x = 0
  · simp [hx,ha.le]
  rw [lintegral_eq_lintegral_meas_lt _ (f := fun z => max 0 (⟪x,z⟫ - a))
    (Eventually.of_forall fun _ => le_max_left _ _) (by fun_prop)]
  have h := log_formula ha (norm_pos_iff.mpr hx) ht
  dsimp only at h
  rw [zero_add, zero_sub] at h
  rw [mul_neg, ← h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← ν_halfspace x (add_pos hu ha) ht]
  congr 1
  ext z
  simp [(mem_Ioi.mp hu).not_gt, lt_sub_iff_add_lt]

lemma integrable_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    Integrable (fun z => max 0 (⟪x,z⟫ - a)) (ν E t) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Eventually.of_forall fun _ => le_max_left _ _
  · rw [lintegral_hinge_ν x ha ht]; exact ENNReal.ofReal_lt_top

/-- Momentum hinge formula. -/
lemma integral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    (∫ z, max 0 (⟪x,z⟫ - a) ∂ν E t) =
      ‖x‖ * -log (1 - exp (-(a / (t*‖x‖)))) := by
  rw [integral_eq_lintegral_of_nonneg_ae _ (by fun_prop), lintegral_hinge_ν x ha ht,
    ENNReal.toReal_ofReal]
  · refine mul_nonneg (norm_nonneg _) (neg_nonneg.mpr (log_nonpos ?_ ?_))
    · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · exact sub_le_self _ (exp_pos _).le
  · exact Eventually.of_forall fun _ => le_max_left _ _

end OAI.NumberTheory.RankCircuits.Momentum
