module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Marginal
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Escape
import OAI.MeasureTheory.Langlands.Mesh

/-! Large time calibration on any one orbit. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open MeasureTheory.Langlands Langlands

open _root_.MeasureTheory Langlands.TimeGroup Filter Topology Set
open scoped ENNReal

theorem tendsto_density : Tendsto density atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have k : Tendsto (fun x : ℝ => 1 - Real.exp (-2 * x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 1)).sub h
  unfold density
  simpa using ENNReal.tendsto_ofReal (k.inv₀ one_ne_zero)

variable {φ : ℝ → ℝ}

private def kernel (φ : ℝ → ℝ) (t x : ℝ) :=
  ENNReal.ofReal (φ (x / t) / t)

private theorem arch (hc : Continuous φ) (hs : tsupport φ ⊆ Ioo 1 2)
    (hm : (∫⁻ x, ENNReal.ofReal (φ x)) = 1) :
    Tendsto (fun t => ∫⁻ x, kernel φ t x * density x) atTop (𝓝 1) := by
  have md : Measurable density := by unfold density; fun_prop
  have lim : Tendsto (fun t => ∫⁻ x, ENNReal.ofReal (φ x) * density (t * x)) atTop (𝓝 1) := by
    rw [← hm]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => 2 * ENNReal.ofReal (φ x))
    · exact Eventually.of_forall fun _ => by fun_prop
    · obtain ⟨b, k⟩ := eventually_atTop.mp (tendsto_density.eventually
        (gt_mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2)))
      filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 0] with t ht ht0
      refine Eventually.of_forall fun x => ?_
      by_cases h : φ x = 0
      · simp [h]
      rw [mul_comm]
      exact mul_le_mul' (k _ (ht.trans
        (le_mul_of_one_le_right ht0 (hs (subset_closure h)).1.le))).le le_rfl
    · rw [lintegral_const_mul' _ _ (by norm_num), hm, mul_one]
      norm_num
    · refine Eventually.of_forall fun x => ?_
      by_cases h : φ x = 0
      · simp [h]
      have hx := zero_lt_one.trans (hs (subset_closure h)).1
      have k : Tendsto (fun t => density (t * x)) atTop (𝓝 1) :=
        tendsto_density.comp (tendsto_id.atTop_mul_const hx)
      simpa using ENNReal.Tendsto.const_mul k
        (Or.inr (ENNReal.ofReal_ne_top (r := φ x)))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Mesh.lintegral_dilate (f := fun x => kernel φ t x * density x)
    (by unfold kernel; fun_prop) ht]
  simp [kernel, ht.ne', ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']

private theorem finite_limit (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hm : (∫⁻ x, ENNReal.ofReal (φ x)) = 1) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun t => ∑' n : ℤ, ENNReal.ofReal P * kernel φ t (n * P)) atTop (𝓝 1) := by
  have ht : Tendsto (fun t => P / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun _ h => div_pos hP h⟩
  rw [← hm]
  apply ((Mesh.riemann_lintegral hc hk).comp ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  apply tsum_congr
  intro n
  simp only [kernel, mul_div_assoc, ← ENNReal.ofReal_mul (div_nonneg hP.le ht0.le),
    ← ENNReal.ofReal_mul hP.le]
  rw [div_mul_eq_mul_div, mul_div_assoc]

private theorem kernel_calibrate {G : Ground} [G.Places] [G.Marginal]
    (hc : Continuous φ) (h : ∀ x, 0 ≤ φ x)
    (hs : tsupport φ ⊆ Ioo 1 2) (hm : (∫ x, φ x) = 1) (χ : G.Pt) :
    Tendsto (fun t => ∫⁻ d, kernel φ t d.1.toAdd ∂G.contact χ) atTop (𝓝 1) := by
  have hk : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)
  have unit : (∫⁻ x, ENNReal.ofReal (φ x)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hk)
      (Eventually.of_forall h), hm, ENNReal.ofReal_one]
  have m (t) : Measurable (kernel φ t) := by unfold kernel; fun_prop
  have k {t : ℝ} (ht : 0 < t) (x : ℝ) (hx : x ≤ 0) : kernel φ t x = 0 := by
    have e : φ (x / t) = 0 := by
      by_contra hn
      exact (zero_lt_one.trans (hs (subset_closure hn)).1).not_ge
        (div_nonpos_of_nonpos_of_nonneg hx ht.le)
    simp [kernel, e]
  cases hp : G.place χ with
  | none =>
    exact (arch hc hs unit).congr' ((eventually_gt_atTop 0).mono fun t ht =>
      (Marginal.infinite (m t) (k ht) hp).symm)
  | some p =>
    exact (finite_limit hc hk unit (log_prime_pos p)).congr'
      ((eventually_gt_atTop 0).mono fun t ht => (Marginal.finite (m t) (k ht) hp).symm)

theorem calibrate (G : Ground) [G.Places] [G.Marginal]
    (hc : Continuous φ) (h : ∀ x, 0 ≤ φ x)
    (hs : tsupport φ ⊆ Ioo 1 2) (hm : (∫ x, φ x) = 1) :
    ∃ F : ℝ → Pattern G.Z,
      (∀ t, 0 < t → (F t).IsCutoff ∧ 1 ∉ (F t).carrier ∧
        ∀ z, F t z = φ (Real.log (scale z) / t) / t) ∧
      ∀ χ, Tendsto (fun t => G.D (F t) 1 1 χ) atTop (𝓝 1) := by
  simp only [scale, Real.log_exp]
  have step (t : ℝ) :
      ∃ F : Pattern G.Z, 0 < t → F.IsCutoff ∧ 1 ∉ F.carrier ∧
        ∀ z, F z = φ (z.1.toAdd / t) / t := by
    by_cases ht : 0 < t
    swap
    · exact ⟨0, fun h => (ht h).elim⟩
    let f (z : G.Z) := φ (z.1.toAdd / t) / t
    have c : Continuous f := (hc.comp (continuous_fst.toAdd.div_const _)).div_const _
    have k : IsCompact {z : G.Z | z.1.toAdd ∈ Icc (1 * t) (2 * t)} := compact_time isCompact_Icc
    have sub : tsupport f ⊆ {z : G.Z | z.1.toAdd ∈ Icc (1 * t) (2 * t)} := by
      refine closure_minimal (fun z hz => ?_) k.isClosed
      have nz : φ (z.1.toAdd / t) ≠ 0 := fun e => hz (by simp [f, e])
      obtain ⟨l, r⟩ := hs (subset_closure nz)
      exact ⟨(le_div_iff₀ ht).mp l.le, (div_le_iff₀ ht).mp r.le⟩
    refine ⟨Pattern.cutoff f c (fun _ => div_nonneg (h _) ht.le)
      (k.of_isClosed_subset (isClosed_tsupport _) sub),
      fun _ => ⟨Pattern.isCutoff_cutoff .., fun h => ?_, fun _ => rfl⟩⟩
    exact ht.not_ge (by simpa using (sub h).1)
  choose F hF using step
  refine ⟨F, hF, fun χ => (kernel_calibrate hc h hs hm χ).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [D, (hF t ht).2.2, kernel]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
