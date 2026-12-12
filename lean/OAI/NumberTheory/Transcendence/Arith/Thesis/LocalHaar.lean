module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Global
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! # Local Haar module

Scaling of `dx` by the module character, normalization of `dmul`. Also local integrability
and estimates for height and Mellin integrals via contraction.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open scoped Pointwise NNReal ENNReal
open Metric Thesis

lemma dx_fin_closedBall_one (v : FinPlace K) :
    (fin v).dx (closedBall 0 1) =
      v.asIdeal.absNorm * (fin v).dx (ball 0 1) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  choose r hr using (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let j (a : 𝓞 K) := algebraMap K (fin v).Completion (a : K)
  have hdist (a b : 𝓞 K) :
      dist (j a) (j b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
    rw [Ideal.Quotient.eq, ← FinPlace.abv_lt_one_iff]
    simp [j, dist_eq_norm, ← map_sub]
  have d : Pairwise (Function.onFun Disjoint (fun i => ball (j (r i)) 1)) := by
    intro i k ne
    refine disjoint_left.mpr fun x h h' => ne ?_
    have e := (hdist (r i) (r k)).mp ((IsUltrametricDist.dist_triangle_max _ x _).trans_lt
      (max_lt (by rw [dist_comm]; exact h) h'))
    rwa [hr,hr] at e
  have cover : closedBall 0 1 = ⋃ i, ball (j (r i)) 1 := by
    ext x
    rw [mem_closedBall, mem_iUnion]
    constructor
    · intro hx
      rw [dist_zero_right] at hx
      obtain ⟨a,ha⟩ := v.approx_integer x hx zero_lt_one
      refine ⟨Ideal.Quotient.mk v.asIdeal a, (IsUltrametricDist.dist_triangle_max x (j a) _).trans_lt
        (max_lt (by rw [dist_comm, dist_eq_norm]; exact ha)
          ((hdist ..).mpr (hr _).symm))⟩
    · rintro ⟨i,hi⟩
      refine (IsUltrametricDist.dist_triangle_max x (j (r i)) _).trans (max_le (le_of_lt hi) ?_)
      simpa [j] using v.abv_le_one (r i)
  rw [cover, measure_iUnion d (fun i => measurableSet_ball)]
  have vol (x) : (fin v).dx (ball x 1) = (fin v).dx (ball 0 1) := by
    rw [← vadd_ball_zero 1 x, measure_vadd]
  simp_rw [show ∀ i, _ from fun i => vol (j (r i))]
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

variable (v : Place K)

lemma distrib_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ≥0∞) =
      v.dx (ball 0 ‖a.val‖) / v.dx (ball 0 1) := by
  rw [distribHaarChar_eq_div (measure_ball_pos v.dx 0 zero_lt_one).ne'
    measure_ball_lt_top.ne, Units.smul_def, smul_unitBall a.ne_zero]

private lemma distrib_real_of {a : v.Completionˣ} (r : ℝ) (hr : 0 ≤ r)
    (h : v.dx (ball 0 ‖a.val‖) = ENNReal.ofReal r * v.dx (ball 0 1)) :
    (distribHaarChar v.Completion a : ℝ) = r := by
  rw [← ENNReal.coe_toReal]
  rw [distrib_eq, h, ENNReal.mul_div_cancel_right (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne, ENNReal.toReal_ofReal hr]

private lemma distrib_step (w : FinPlace K) (a : (fin w).Completionˣ) (ha : ‖a.val‖ = w.step) :
    (distribHaarChar (fin w).Completion a : ℝ) = w.step ^ w.deg := by
  rw [w.step_pow_deg]
  apply distrib_real_of _ _ (by positivity)
  have heq : ball (0 : (fin w).Completion) w.step = closedBall 0 1 := by
    ext x; simpa using w.norm_lt_step_iff x
  rw [ha, heq, dx_fin_closedBall_one, ENNReal.ofReal_natCast]

lemma distribHaarChar_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ) = v.moduleCharacter a := by
  cases v with
  | inf w =>
    apply distrib_real_of _ _ ((inf w).moduleCharacter_nonneg _)
    rw [Measure.addHaar_ball _ _ (norm_nonneg _), Infinity.finrank]
    rfl
  | fin w =>
    obtain ⟨n,hn⟩ := w.norm_eq_step a.ne_zero
    obtain ⟨b,hb⟩ := w.ord_surjective (-1)
    have hb' : ‖b.val‖ = w.step := by rw [w.norm_eq, hb, neg_neg, zpow_one]
    have e : distribHaarChar (fin w).Completion a = distribHaarChar (fin w).Completion (b^n) := by
      apply ENNReal.coe_injective
      rw [distrib_eq, distrib_eq, Units.val_zpow_eq_zpow_val, norm_zpow, hb', hn]
    rw [e, map_zpow, NNReal.coe_zpow, distrib_step _ _ hb', moduleCharacter_def, hn, deg_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma dx_smul (a : v.Completionˣ) (s : Set v.Completion) :
    v.dx (a • s) = ENNReal.ofReal (v.moduleCharacter a) * v.dx s := by
  rw [← distribHaarChar_mul, ← distribHaarChar_eq, ENNReal.ofReal_coe_nnreal]

lemma map_mul_dx (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change v.dx ((a • ·) ⁻¹' s) = _
  rw [preimage_smul, dx_smul, Units.val_inv_eq_inv_val, map_inv₀]
  rfl

lemma integral_mul_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : v.Completionˣ) (f : v.Completion → E) :
    ∫ x, f (a.val * x) ∂v.dx = (v.moduleCharacter a)⁻¹ • ∫ x, f x ∂v.dx := by
  have he : MeasurableEmbedding (a.val * ·) :=
    (Homeomorph.mulLeft₀ _ a.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_mul_dx, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos _)).le]

lemma fourier_dilate (f : v.Completion → ℂ) (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x) := by
  unfold fourier
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← integral_mul_dx]
  congr 1
  funext y
  rw [mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]

lemma measurableEmbedding_val : MeasurableEmbedding (Units.val : v.Completionˣ → _) :=
  Units.isOpenEmbedding_val.measurableEmbedding

def unitsDx : Measure v.Completionˣ := v.dx.comap Units.val

lemma map_unitsDx : v.unitsDx.map Units.val = v.dx := by
  rw [unitsDx, v.measurableEmbedding_val.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [show ∀ᵐ x ∂v.dx, x ≠ 0 by simp [ae_iff]] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩

lemma map_mul_unitsDx (a : v.Completionˣ) :
    v.unitsDx.map (a * ·) = ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.unitsDx := by
  have h := v.measurableEmbedding_val
  apply h.map_injective
  rw [Measure.map_smul, map_unitsDx, ← map_mul_dx]
  conv_rhs =>
    rw [← map_unitsDx, Measure.map_map (by fun_prop) h.measurable]
  · rw [Measure.map_map h.measurable (by fun_prop)]
    rfl
  · exact h.measurable.aemeasurable

instance : v.unitsDx.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ Units.isOpenEmbedding_val

instance : IsFiniteMeasureOnCompacts v.unitsDx := by
  constructor
  intro s hs
  rw [unitsDx, v.measurableEmbedding_val.comap_apply]
  exact (hs.image Units.continuous_val).measure_lt_top

private def weightDmul (a : v.Completionˣ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.moduleCharacter a)⁻¹)

private lemma densityDmul_def :
    v.densityDmul = v.unitsDx.withDensity v.weightDmul := rfl

private lemma weightDmul_pos (a) : 0 < v.weightDmul a :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (v.moduleCharacter_pos _))

private lemma weightDmul_fin (a) : v.weightDmul a < ∞ := ENNReal.ofReal_lt_top

private lemma weightDmul_mul (a b) :
    v.weightDmul (a*b) = v.weightDmul a * v.weightDmul b := by
  rw [weightDmul, Units.val_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_pos.mpr (v.moduleCharacter_pos _)).le]
  rfl

lemma continuous_inv_moduleCharacter :
    Continuous (fun a : v.Completionˣ => (v.moduleCharacter a)⁻¹) :=
  Continuous.inv₀ (by fun_prop) (fun a => (v.moduleCharacter_pos a).ne')

private lemma weightDmul_measurable : Measurable v.weightDmul :=
  (ENNReal.continuous_ofReal.comp v.continuous_inv_moduleCharacter).measurable

instance : v.densityDmul.IsHaarMeasure := by
  rw [densityDmul_def]
  have : IsLocallyFiniteMeasure (v.unitsDx.withDensity v.weightDmul) :=
    IsLocallyFiniteMeasure.withDensity_ofReal v.continuous_inv_moduleCharacter
  have : (v.unitsDx.withDensity v.weightDmul).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' v.weightDmul_measurable.aemeasurable
      (Eventually.of_forall fun a => (v.weightDmul_pos a).ne')).isOpenPosMeasure
  refine { map_mul_left_eq_self := fun a => ?_ }
  ext s hs
  have hm : Measurable (a * ·) := by fun_prop
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj (v.weightDmul_pos a).ne' (v.weightDmul_fin a).ne).mp
  have h := setLIntegral_map (μ := v.unitsDx) hs v.weightDmul_measurable hm
  simp_rw [map_mul_unitsDx, Measure.restrict_smul, lintegral_smul_measure, weightDmul_mul] at h
  rw [lintegral_const_mul' _ _ (v.weightDmul_fin _).ne] at h
  exact h.symm

lemma dmul_of_isInf (hv : v.IsInf) : v.dmul = v.densityDmul := by
  rw [dmul, ite_eq_left hv, ite_eq_left (inferInstance : v.densityDmul.IsHaarMeasure)]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weightDmul_toReal (a) :
    (v.weightDmul a).toReal = (v.moduleCharacter a.val)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos a)).le

/-- Archimedean multiplicative integration = additive with density.
State the two conclusions together; the variant with explicit `unitOf` follows. -/
lemma dmul_transfer (hv : v.IsInf)
    (f : v.Completionˣ → E) (g : v.Completion → E)
    (h : ∀ x : v.Completionˣ, (v.moduleCharacter x)⁻¹ • f x = g x) :
    (Integrable f v.dmul ↔ Integrable g v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, g x ∂v.dx := by
  rw [dmul_of_isInf v hv, densityDmul_def, ← map_unitsDx,
    v.measurableEmbedding_val.integral_map, v.measurableEmbedding_val.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin),
    integral_withDensity_eq_integral_toReal_smul v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin)]
  simp [weightDmul_toReal,h,Function.comp_def]

end

lemma dmul_unitOf (hv : v.IsInf) (f : v.Completionˣ → ℂ) :
    (Integrable f v.dmul ↔ Integrable (fun x => f (unitOf x) / v.moduleCharacter x) v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, f (unitOf x) / v.moduleCharacter x ∂v.dx := by
  apply dmul_transfer v hv
  intro x
  rw [Complex.real_smul, Complex.ofReal_inv, unitOf_val, div_eq_inv_mul]

private lemma scaled_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (h₀ : 0 < μ s) (h₁ : μ s < ∞) :
    (ENNReal.ofReal (positiveOrOne ((μ.real s)⁻¹)) • μ) s = 1 := by
  have hp := ENNReal.toReal_pos h₀.ne' h₁.ne
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def, positiveOrOne, ite_eq_left (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal h₁.ne, ENNReal.inv_mul_cancel h₀.ne' h₁.ne]

lemma dmul_units (w : FinPlace K) :
    (fin w).dmul ((fin w).subgroup : Set _) = 1 := by
  have hv := not_isInf_fin w
  have e : {x : (fin w).Completionˣ | ‖x.val‖ = 1} = ((fin w).subgroup : Set _) := by
    ext; simp
  rw [dmul, ite_eq_right hv, e]
  exact scaled_volume _ _
    ((fin w).isOpen_subgroup.measure_pos _ ⟨1, Subgroup.one_mem _⟩)
    (((fin w).isCompact_subgroup hv).measure_lt_top)

namespace Infinity

variable {w : InfinitePlace K}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NumberField K] in
lemma degReal (hw : w.IsReal) : (inf w).deg = 1 :=
  InfinitePlace.mult_isReal ⟨w,hw⟩

omit [NumberField K] in
lemma degComplex (hw : w.IsComplex) : (inf w).deg = 2 :=
  InfinitePlace.mult_isComplex ⟨w,hw⟩

lemma moduleReal (hw : w.IsReal) (x) :
    (inf w).moduleCharacter x = |equivReal hw x| := by
  rw [moduleCharacter_def, degReal hw, pow_one, ← Real.norm_eq_abs, norm_equivReal]

lemma moduleComplex (hw : w.IsComplex) (x) :
    (inf w).moduleCharacter x = ‖equivComplex hw x‖^2 := by
  rw [moduleCharacter_def, degComplex hw, norm_equivComplex]

lemma integral_dx_real (hw : w.IsReal) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = ∫ x, f ((equivReal hw).symm x) := by
  rw [dx_real hw]
  let e := (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  exact e.measurableEmbedding.integral_map f

lemma integral_dx_complex (hw : w.IsComplex) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = (2 : ℝ) • ∫ x, f ((equivComplex hw).symm x) := by
  rw [dx_complex hw]
  have he : MeasurableEmbedding (equivComplex hw).symm :=
    (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he.integral_map, integral_smul_measure]
  simp

/-- Multiplicative integral at a real place as a Lebesgue integral.
`g` should include the density factor; no need to know its value at 0. -/
lemma dmul_real (hw : w.IsReal)
    (f : (inf w).Completionˣ → ℂ) (g : ℝ → ℂ)
    (h : ∀ x : (inf w).Completionˣ, f x / (|equivReal hw x| : ℝ) = g (equivReal hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivReal hw x)) (by
    intro x
    rw [←h, moduleReal hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivReal hw).symm :=
      (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_real hw, emb.integrable_map_iff]
    simp [Function.comp_def]
  · rw [integral_dx_real hw]; simp

lemma dmul_complex (hw : w.IsComplex)
    (f : (inf w).Completionˣ → ℂ) (g : ℂ → ℂ)
    (h : ∀ x : (inf w).Completionˣ,
      f x / (‖equivComplex hw x‖^2 : ℝ) = g (equivComplex hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = 2 * ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivComplex hw x)) (by
    intro x
    rw [←h, moduleComplex hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivComplex hw).symm :=
      (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_complex hw, emb.integrable_map_iff,
      integrable_smul_measure (by norm_num) (by simp)]
    simp [Function.comp_def]
  · rw [integral_dx_complex hw, Complex.real_smul]; simp

end Infinity

/-! ## Local integrability and estimates -/

private lemma eLp_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal C ↔ Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  by_cases hi : Integrable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.ofReal_le_ofReal_iff hc]
    simp [hi, abs_of_nonneg (hp _)]
  simp only [hi, false_and, iff_false]
  intro h
  have hf : MemLp f 1 μ := h.trans_lt ENNReal.ofReal_lt_top
  exact hi (memLp_one_iff_integrable.mp hf)

/-- Contraction bound. Used with powers of the module, on the additive or
multiplicative group. -/
private lemma contraction_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (ht : MeasurableEmbedding T) {c d : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ d) (hcd : c*d < 1) (hmap : μ.map T = ENNReal.ofReal d • μ)
    {s : Set α} (hs : MeasurableSet s) (hs' : μ s < ∞)
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (h : ∀ x ∉ s, f x ≤ c * f (T x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real s / (1 - c*d) := by
  have hd' := sub_pos.mpr hcd
  have hc0 := div_nonneg (measureReal_nonneg (μ := μ) (s := s)) hd'.le
  let F (n : ℕ) (x) := max 0 (f x - c^n)
  have hfm (n) : Measurable (F n) := measurable_const.max (hm.sub_const _)
  have hfp (n x) : 0 ≤ F n x := le_max_left ..
  rw [← eLp_le_iff hm hp hc0]
  have htend (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [sub_zero,max_eq_right (hp x)] using
      (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := f x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'))
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_)
    (fun n => (hfm n).aestronglyMeasurable) hm.aestronglyMeasurable (Eventually.of_forall htend)
  rw [eLp_le_iff (hfm n) (hfp n) hc0]
  induction n with
  | zero =>
    have he : F 0 = 0 := by funext x; simp [F,hb]
    simp [he,hc0]
  | succ n ih =>
    have step (x) : F (n+1) x ≤ s.indicator 1 x + c * F n (T x) := by
      have hmul := mul_nonneg hc (hfp n (T x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (max_le zero_le_one ((sub_le_self _ (pow_nonneg hc _)).trans (hb _))).trans
          (le_add_of_nonneg_right hmul)
      rw [indicator_of_notMem hx, zero_add]
      refine max_le hmul (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hc))
      rw [pow_succ', mul_sub]
      gcongr
      exact h x hx
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hs'.ne)
    have hi' : Integrable (fun x => c * F n (T x)) μ := by
      apply Integrable.const_mul
      apply (ht.integrable_map_iff (g := F n)).mp
      rw [hmap]
      exact ih.1.smul_measure ENNReal.ofReal_ne_top
    have hi'' := (hi.add hi').mono_nonneg (hfm _).aestronglyMeasurable
      (Eventually.of_forall (hfp _)) (Eventually.of_forall step)
    refine ⟨hi'', (integral_mono hi'' (hi.add hi') step).trans ?_⟩
    rw [integral_add' hi hi', integral_indicator_one hs, integral_const_mul,
      ← ht.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
      ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hd)
    linarith [div_mul_cancel₀ (μ.real s) hd'.ne']

lemma exists_large_unit : ∃ a : v.Completionˣ, 1 < ‖a.val‖ := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm v.Completion
  exact ⟨Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)), ha⟩

lemma one_lt_mc {x : v.Completion} (hx : 1 < ‖x‖) : 1 < v.moduleCharacter x :=
  one_lt_pow₀ hx v.deg_pos.ne'

lemma one_le_mc {x : v.Completion} (hx : 1 ≤ ‖x‖) : 1 ≤ v.moduleCharacter x :=
  one_le_pow₀ hx

lemma mc_le_one {x : v.Completion} (hx : ‖x‖ ≤ 1) : v.moduleCharacter x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hx

def invCube (x : v.Completion) : ℝ :=
  (max 1 (v.moduleCharacter x) ^ 3)⁻¹

lemma invCube_small (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.invCube x = 1 := by
  simp [invCube, mc_le_one v hx]

lemma invCube_nonneg (x) : 0 ≤ v.invCube x := by
  unfold invCube; positivity

lemma invCube_le (x) : v.invCube x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))

@[fun_prop] lemma continuous_invCube : Continuous v.invCube := by
  unfold invCube
  exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)

lemma invCube_bound (a : v.Completionˣ) (ha : 1 < ‖a.val‖) :
    Integrable v.invCube v.dx ∧
    (∫ x, v.invCube x ∂v.dx) ≤ v.dx.real (ball 0 ‖a.val‖) / (1 - (v.moduleCharacter a ^ 2)⁻¹) := by
  have ha' := v.one_lt_mc ha
  have hp := zero_lt_one.trans ha'
  have he : (v.moduleCharacter a ^ 2)⁻¹ = (v.moduleCharacter a ^ 3)⁻¹ * v.moduleCharacter a := by
    field_simp
  rw [he]
  refine contraction_bound
    (T := fun x => (a⁻¹).val * x)
    (Homeomorph.mulLeft₀ _ (a⁻¹).ne_zero).measurableEmbedding (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide))) hp.le
    (by rw [←he]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide)))
    ?_ measurableSet_ball measure_ball_lt_top v.continuous_invCube.measurable v.invCube_nonneg
    v.invCube_le ?_
  · rw [map_mul_dx, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  intro x hx
  have hx' : ‖a.val‖ ≤ ‖x‖ := by simpa using hx
  rw [Units.val_inv_eq_inv_val]
  have h : 1 ≤ ‖a.val⁻¹ * x‖ := by
    rw [norm_mul,norm_inv,le_inv_mul_iff₀ (zero_lt_one.trans ha),mul_one]
    exact hx'
  rw [invCube, invCube, max_eq_right (v.one_le_mc (ha.le.trans hx')),
    max_eq_right (v.one_le_mc h), map_mul, map_inv₀,
    ← mul_inv, ← mul_pow, mul_inv_cancel_left₀ hp.ne']

lemma integrable_invCube : Integrable v.invCube v.dx := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  exact (v.invCube_bound a ha).1

lemma invCube_bound_fin (w : FinPlace K)
    (hv : (fin w).dx ((fin w).subring : Set _) = 1) :
    (∫ x, (fin w).invCube x ∂(fin w).dx) ≤
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2:ℝ)))⁻¹ := by
  obtain ⟨a,ha⟩ := w.ord_surjective (-1)
  have ha' : ‖a.val‖ = w.step := by rw [w.norm_eq,ha,neg_neg,zpow_one]
  have he : ball (0 : (fin w).Completion) w.step = ((fin w).subring : Set _) := by
    ext x; simpa using w.norm_lt_step_iff x
  refine ((fin w).invCube_bound a (ha'.symm ▸ w.one_lt_step)).2.trans_eq ?_
  rw [moduleCharacter_def, ha', deg_fin, w.step_pow_deg, he, measureReal_def, hv,
    ENNReal.toReal_one, one_div, Real.rpow_neg (by positivity)]
  norm_num

/-- Local module power, truncated to the unit ball. -/
def smallPower (s : ℝ) (x : v.Completionˣ) : ℝ :=
  if ‖x.val‖ ≤ 1 then (v.moduleCharacter x)^s else 0

lemma smallPower_nonneg (s) (x) : 0 ≤ v.smallPower s x := by
  unfold smallPower
  split
  · exact Real.rpow_nonneg (v.moduleCharacter_pos x).le _
  exact le_rfl

lemma isCompact_units_preimage {s : Set v.Completion}
    (hs : IsCompact s) (h0 : 0 ∉ s) : IsCompact (Units.val ⁻¹' s) := by
  have sub : s ⊆ range Units.val := fun x hx =>
    ⟨Units.mk0 x (by rintro rfl; contradiction), rfl⟩
  rwa [Units.isEmbedding_val₀.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]

lemma isCompact_units_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : v.Completionˣ | ‖x.val‖ ∈ Icc r R} := by
  apply v.isCompact_units_preimage (s := {x | ‖x‖ ∈ Icc r R})
  · apply (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using hx.2
  simp [hr.not_ge]

lemma integrable_smallPower {s : ℝ} (hs : 0 < s) :
    Integrable (v.smallPower s) v.dmul := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  have hp := Real.one_lt_rpow (v.one_lt_mc ha) hs
  have hc := inv_lt_one_of_one_lt₀ hp
  have hc0 := inv_pos.mpr (zero_lt_one.trans hp)
  have ha' := zero_lt_one.trans ha
  have hcp := v.isCompact_units_shell (inv_pos.mpr ha') 1
  refine (contraction_bound (T := fun x => a*x) (Homeomorph.mulLeft a).measurableEmbedding hc0.le hc
    zero_le_one (by rwa [mul_one]) (by simpa using map_mul_left_eq_self v.dmul a)
    hcp.measurableSet hcp.measure_lt_top ?_ (v.smallPower_nonneg s) ?_ ?_).1
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  · intro x
    unfold smallPower
    split
    · next hx => exact Real.rpow_le_one (v.moduleCharacter_pos x).le (v.mc_le_one hx) hs.le
    · exact zero_le_one
  · intro x hx
    rw [smallPower]
    split
    · next hx' =>
      have h : ‖x.val‖ ≤ ‖a.val‖⁻¹ := le_of_not_ge fun h => hx ⟨h,hx'⟩
      have h' : ‖(a*x).val‖ ≤ 1 := by rwa [Units.val_mul,norm_mul,← le_inv_mul_iff₀ ha',mul_one]
      rw [smallPower, ite_eq_left h', Units.val_mul, map_mul,
        Real.mul_rpow (v.moduleCharacter_pos a).le (v.moduleCharacter_pos x).le,
        inv_mul_cancel_left₀ (zero_lt_one.trans hp).ne']
    · exact mul_nonneg hc0.le (v.smallPower_nonneg _ _)

lemma Test.integrable_mul_power {v : Place K} {f : v.Completion → ℂ}
    (hf : v.Test f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : v.Completionˣ => ‖f x‖ * (v.moduleCharacter x)^s) v.dmul := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨C,hc,hb⟩ := hf.decay n
  have hi := ((v.integrable_smallPower hs).add
    (v.integrable_smallPower (sub_pos.mpr hn)).comp_inv).const_mul C
  have hfc := hf.continuous
  apply hi.mono_nonneg
  · apply Measurable.aestronglyMeasurable; fun_prop
  · exact Eventually.of_forall fun x =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v.moduleCharacter_pos x).le _)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.add_apply,mul_add]
  specialize hb x
  have hp := v.moduleCharacter_pos x
  rcases le_total ‖x.val‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc.le (v.smallPower_nonneg _ _))
    rw [max_eq_left (v.mc_le_one h), one_pow, one_mul] at hb
    rw [smallPower, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)
  · refine le_add_of_nonneg_of_le (mul_nonneg hc.le (v.smallPower_nonneg _ _)) ?_
    rw [max_eq_right (v.one_le_mc h)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (v.smallPower_nonneg _ _))
    have h' : ‖(x⁻¹).val‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h
    rw [smallPower, ite_eq_left h', Units.val_inv_eq_inv_val, map_inv₀, Real.inv_rpow hp.le,
      ← Real.rpow_neg hp.le, mul_comm (_^n), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hp, neg_sub, add_sub_cancel]

end OAI.NumberTheory.Transcendence.Arith.Place
