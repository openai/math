module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.LieAlg.Domain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Haar measure in Lie coordinates

We construct, on a suitable exponential chart, the local measure
obtained from the explicit density `expJac`; we show that left translates
agree on overlaps by the change of variables formula. Their supremum
gives an extension. Uniqueness up to scale then gives the assertions.
-/

open Filter Topology MeasureTheory
open scoped ContDiff

open Measure
open scoped NNReal ENNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Extend a local Haar measure by taking the supremum of translates. -/
private lemma extend [IsTopologicalGroup G] (L : Measure G) {Ω : Set G} (hΩ : MeasurableSet Ω)
    (h : ∀ (g : G) (s : Set G), MeasurableSet s → s ⊆ Ω → L ((g * ·) ⁻¹' s) ≤ L s) :
    ∃ N : Measure G, N.IsMulLeftInvariant ∧ N.restrict Ω = L.restrict Ω := by
  let tr (g : G) (m : Measure G) := m.map (g * ·)
  let N := ⨆ g, tr g L
  have mono g : Monotone (tr g) := fun _ _ h ↦ Measure.map_mono h (measurable_const_mul _)
  have mul g k m : tr g (tr k m) = tr (g * k) m := by
    unfold tr
    rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
    simp only [Function.comp_def, mul_assoc]
  have one m : tr 1 m = m := by simp [tr]
  have le g : tr g L ≤ N := le_iSup (fun x ↦ tr x L) g
  have lo g : N ≤ tr g N := by
    apply iSup_le
    intro k
    simpa only [mul, mul_inv_cancel_left] using mono g (le (g⁻¹ * k))
  have inv g : tr g N = N := by
    apply le_antisymm _ (lo _)
    simpa only [mul, mul_inv_cancel, one] using mono g (lo g⁻¹)
  refine ⟨N, ⟨inv⟩, le_antisymm ?_
    (restrict_mono_measure (by simpa [one] using le 1) _)⟩
  have hb : N ≤ L.restrict Ω + N.restrict Ωᶜ := by
    apply iSup_le
    intro g
    rw [← restrict_add_restrict_compl (μ := tr g L) hΩ]
    refine add_le_add ?_ (restrict_mono_measure (le _) _)
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [restrict_apply hs, restrict_apply hs, show tr g L = _ from rfl,
      Measure.map_apply (measurable_const_mul _) (hs.inter hΩ)]
    exact h _ _ (hs.inter hΩ) Set.inter_subset_right
  simpa [restrict_add, restrict_restrict hΩ] using restrict_mono_measure hb Ω

variable [IsMatrixLie G] (μ : Measure G) [IsHaarMeasure μ]

private lemma proportional (L : Measure G) {Ω : Set G}
    (hΩ : MeasurableSet Ω) (h1 : Ω ∈ 𝓝 1) (hp : 0 < L Ω) (hf : L Ω < ⊤)
    (h : ∀ (g : G) (s : Set G), MeasurableSet s → s ⊆ Ω → L ((g * ·) ⁻¹' s) ≤ L s) :
    ∃ c : ℝ, 0 < c ∧ μ.restrict Ω = ENNReal.ofReal c • L.restrict Ω := by
  obtain ⟨N, hi, e⟩ := extend L hΩ h
  have he : N Ω = L Ω := by simpa using congrArg (fun m : Measure G ↦ m Set.univ) e
  have : IsLocallyFiniteMeasure N := by
    refine ⟨fun g ↦ ⟨(g⁻¹ * ·) ⁻¹' Ω, ?_, ?_⟩⟩
    · exact (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa)
    · rwa [← Measure.map_apply (measurable_const_mul _) hΩ, hi.map_mul_left_eq_self, he]
  let a := haarScalarFactor N μ
  have ha : N = (a : ℝ≥0∞) • μ := isMulLeftInvariant_eq_smul N μ
  have hz : a ≠ 0 := by
    intro hn
    rw [ha, hn] at he
    simp at he
    exact hp.ne he
  refine ⟨(a : ℝ)⁻¹, by positivity, ?_⟩
  rw [← e, ha, restrict_smul, smul_smul,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_coe_nnreal,
    ENNReal.inv_mul_cancel (by simpa) (by simp), one_smul]

omit [IsMatrixLie G] [MeasurableSpace G] [BorelSpace G] in
private lemma density_bounds {s : Set (LieAlg G)} (hs : MeasurableSet s)
    {a b : ℝ} (h : ∀ x ∈ s, expJac x ∈ Set.Icc a b) :
    (∫⁻ x in s, ENNReal.ofReal (expJac x)) ∈
      Set.Icc (ENNReal.ofReal a * volume s) (ENNReal.ofReal b * volume s) := by
  rw [← setLIntegral_const, ← setLIntegral_const]
  exact ⟨lintegral_mono_ae (by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ENNReal.ofReal_le_ofReal (h x hx).1),
    setLIntegral_mono measurable_const (fun x hx ↦ ENNReal.ofReal_le_ofReal (h x hx).2)⟩

private def localMeasure (U : Set (LieAlg G)) : Measure G :=
  mapOrZero exp ((volume.restrict U).withDensity fun x ↦ ENNReal.ofReal (expJac x))

private lemma local_apply (U : Set (LieAlg G)) {s : Set G} (hs : MeasurableSet s) :
    localMeasure U s = ∫⁻ x in exp ⁻¹' s ∩ U, ENNReal.ofReal (expJac x) := by
  rw [localMeasure, mapOrZero_eq_map continuous_exp.measurable.aemeasurable, Measure.map_apply continuous_exp.measurable hs,
    withDensity_apply _ (hs.preimage continuous_exp.measurable),
    restrict_restrict (hs.preimage continuous_exp.measurable)]

private lemma local_invariant {U : Set (LieAlg G)} (h : ExpDomain U)
    (g : G) (s : Set G) (hs : MeasurableSet s) (hsu : s ⊆ exp '' U) :
    localMeasure U ((g * ·) ⁻¹' s) ≤ localMeasure U s := by
  let r (x : LieAlg G) := log (g * exp x)
  let S := exp ⁻¹' ((g * ·) ⁻¹' s) ∩ U
  have hm := hs.preimage (measurable_const_mul g)
  have hS : MeasurableSet S := (hm.preimage continuous_exp.measurable).inter h.isOpen.measurableSet
  have he {x} (hx : x ∈ S) : exp (r x) = g * exp x ∧ r x ∈ U := by
    obtain ⟨y, hy, ey⟩ := hsu hx.1
    dsimp only at ey
    rw [show r x = y by unfold r; rw [← ey, h.left hy]]
    exact ⟨ey, hy⟩
  have sub : r '' S ⊆ exp ⁻¹' s ∩ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨show exp (r x) ∈ s by rw [(he hx).1]; exact hx.1, (he hx).2⟩
  have inj : Set.InjOn r S := by
    intro x hx y hy e
    apply h.left.injOn hx.2 hy.2
    exact mul_left_cancel (a := g) (by rw [← (he hx).1, ← (he hy).1, e])
  have hd (x) (hx : x ∈ S) : HasFDerivWithinAt r (fderiv ℝ r x) S x :=
    (h.transition (hsu hx.1)).1.hasFDerivAt.hasFDerivWithinAt
  rw [local_apply _ hm, local_apply _ hs]
  apply le_of_eq_of_le _ (lintegral_mono_set sub)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hd inj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with x hx
  have ej : expJac x = expJac (r x) * (fderiv ℝ r x).det := by
    rw [expJac, (h.transition (hsu hx.1)).2]
    exact LinearMap.det_comp _ _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, ← abs_of_pos (h.pos (he hx).2),
    ← abs_mul, ← ej, abs_of_pos (h.pos hx.2)]

public lemma ExpDomain.haar {U : Set (LieAlg G)} (h : ExpDomain U) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, MeasurableSet s → s ⊆ exp '' U →
      μ s = ENNReal.ofReal c * ∫⁻ x in exp ⁻¹' s ∩ U, ENNReal.ofReal (expJac x) := by
  have ho := h.isOpen_image.measurableSet
  have hn : exp '' U ∈ 𝓝 1 := h.isOpen_image.mem_nhds ⟨_, h.zero_mem, exp_zero⟩
  have hb := density_bounds h.isOpen.measurableSet h.bounds
  have hv := local_apply U ho
  rw [Set.inter_eq_self_of_subset_right (Set.subset_preimage_image _ _)] at hv
  have hp : 0 < localMeasure U (exp '' U) := by
    rw [hv]
    exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num)
      (h.isOpen.measure_pos _ ⟨_, h.zero_mem⟩).ne') hb.1
  have hf : localMeasure U (exp '' U) < ⊤ := by
    rw [hv]
    exact hb.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono subset_closure).trans_lt h.compact.measure_lt_top))
  obtain ⟨c, hc, e⟩ := proportional μ _ ho hn hp hf (local_invariant h)
  refine ⟨c, hc, fun s hs hu ↦ ?_⟩
  simpa [restrict_apply hs, Set.inter_eq_self_of_subset_left hu, local_apply _ hs]
    using congrArg (fun m : Measure G ↦ m s) e

public lemma haar_exp :
    ∃ (U : Set (LieAlg G)) (f : LieAlg G → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn ℝ ω f U ∧ (∀ x ∈ U, 0 < f x) ∧ IsOpen (exp '' U) ∧
      μ.restrict (exp '' U) =
        Measure.map exp ((volume.restrict U).withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      Set.LeftInvOn log exp U := by
  obtain ⟨U, h⟩ := exists_expDomain G
  obtain ⟨c, hc, e⟩ := h.haar μ
  refine ⟨U, fun x ↦ c * expJac x, h.isOpen, h.zero_mem, contDiffOn_const.mul h.smooth,
    fun x hx ↦ mul_pos hc (h.pos hx), h.isOpen_image, ?_, h.left⟩
  ext s hs
  rw [restrict_apply hs, e _ (hs.inter h.isOpen_image.measurableSet) Set.inter_subset_right,
    Measure.map_apply continuous_exp.measurable hs,
    withDensity_apply _ (hs.preimage continuous_exp.measurable),
    restrict_restrict (hs.preimage continuous_exp.measurable), Set.preimage_inter, Set.inter_assoc,
    Set.inter_eq_self_of_subset_right (Set.subset_preimage_image _ _)]
  simp_rw [ENNReal.ofReal_mul hc.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

open Metric

omit [MeasurableSpace G] [BorelSpace G] [IsMatrixLie G] in
private lemma vol_pos {r : ℝ} (hr : 0 < r) : 0 < (volume (ball (0 : LieAlg G) r)).toReal :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr hr)).ne' measure_ball_lt_top.ne

omit [MeasurableSpace G] [BorelSpace G] in
private lemma density_ratio :
    Tendsto (fun r ↦
      (∫⁻ x in ball (0 : LieAlg G) r, ENNReal.ofReal (expJac x)).toReal /
      (volume (ball (0 : LieAlg G) r)).toReal) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hε zero_lt_one)
  have h : ∀ᶠ x : LieAlg G in 𝓝 0, expJac x ∈ Set.Icc (1 - d) (1 + d) :=
    contDiffAt_expJac.continuousAt.eventually (by
      rw [expJac_zero]
      exact Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r, hr, e⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  obtain ⟨l, u⟩ := density_bounds (s := ball (0 : LieAlg G) t) measurableSet_ball
    (fun x hx ↦ e (lt_trans hx ht.2))
  have hb : ENNReal.ofReal (1 + d) * volume (ball (0 : LieAlg G) t) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have l' := ENNReal.toReal_mono (u.trans_lt hb).ne l
  have u' := ENNReal.toReal_mono hb.ne u
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (lt_min_iff.mp hd').2.le)] at l'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at u'
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (lt_min_iff.mp hd').1
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr ((div_le_iff₀ (vol_pos ht.1)).mpr u'),
    sub_le_comm.mp ((le_div_iff₀ (vol_pos ht.1)).mpr l')⟩

public lemma haar_exp_ball_asymptotic :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun r ↦ μ.real (exp '' Metric.ball 0 r) / r ^ Module.finrank ℝ (LieAlg G))
      (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨U, h⟩ := exists_expDomain G
  obtain ⟨c, hc, e⟩ := h.haar μ
  have hp := vol_pos (G := G) zero_lt_one
  refine ⟨_, mul_pos hc hp, ?_⟩
  nth_rw 1 [← mul_one (c * _)]
  apply (tendsto_const_nhds.mul (density_ratio (G := G))).congr'
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp (h.isOpen.mem_nhds h.zero_mem)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have sub := (ball_subset_ball ht.2.le).trans hu
  have hm := measurableSet_ball.image_of_measurable_injOn continuous_exp.measurable
    (h.left.injOn.mono sub)
  rw [measureReal_def, e _ hm (Set.image_mono sub), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have he : exp ⁻¹' (exp '' ball 0 t) ∩ U = ball 0 t := by
    apply Set.Subset.antisymm _ (Set.subset_inter (Set.subset_preimage_image ..) sub)
    rintro x ⟨⟨y, hy, e⟩, hx⟩
    exact h.left.injOn (sub hy) hx e ▸ hy
  rw [he, Measure.addHaar_ball_of_pos volume 0 ht.1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.1.le _)]
  field_simp

end OAI.NumberTheory.Langlands.LieAlg
