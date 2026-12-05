module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import OAI.Yamabe.Uhlenbeck.LpBasic

namespace OAI

/-!
# Lp bounds, integrals, and limits
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates.LpBound

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedAddCommGroup F] {μ : Measure X} {p : ℝ≥0∞} {f : X → E} {C : ℝ}

lemma integrable_norm_rpow (h : LpBound μ p f C)
    (hf : AEStronglyMeasurable (fun x => ‖f x‖) μ) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    Integrable (fun x => ‖f x‖ ^ p.toReal) μ := by
  simpa only [norm_norm] using (h.norm.memLp hf).integrable_norm_rpow hp hp'

private lemma ae_of_rpow (hi : Integrable (fun x => ‖f x‖ ^ p.toReal) μ) (hp : p.toReal ≠ 0) :
    AEStronglyMeasurable (fun x => ‖f x‖) μ := by
  simpa only [Real.rpow_rpow_inv (norm_nonneg _) hp] using
    (hi.aestronglyMeasurable.aemeasurable.pow_const p.toReal⁻¹).aestronglyMeasurable

private lemma lpNorm_rel (hf : AEStronglyMeasurable (fun x => ‖f x‖) μ)
    (hp : p ≠ 0) (hp' : p ≠ ∞) :
    lpNorm (fun x => ‖f x‖) p μ ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hp hp' hf]
  simp only [norm_norm]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity)
    (ENNReal.toReal_pos hp hp').ne'

lemma integral_norm_rpow_le (h : LpBound μ p f C) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    (∫ x, ‖f x‖ ^ p.toReal ∂μ) ≤ C ^ p.toReal := by
  by_cases hi : Integrable (fun x => ‖f x‖ ^ p.toReal) μ
  · have hf := ae_of_rpow hi (ENNReal.toReal_pos hp hp').ne'
    rw [← lpNorm_rel hf hp hp']
    exact Real.rpow_le_rpow lpNorm_nonneg h.norm.lpNorm_le ENNReal.toReal_nonneg
  · rw [integral_undef hi]
    exact Real.rpow_nonneg h.nonneg _

lemma of_integral_norm_rpow (hp : p ≠ 0) (hp' : p ≠ ∞) (hC : 0 ≤ C)
    (hi : Integrable (fun x => ‖f x‖ ^ p.toReal) μ)
    (h : (∫ x, ‖f x‖ ^ p.toReal ∂μ) ≤ C ^ p.toReal) :
    LpBound μ p f C := by
  have hf := ae_of_rpow hi (ENNReal.toReal_pos hp hp').ne'
  apply of_norm
  apply of_memLp
  · apply (integrable_norm_rpow_iff hf hp hp').mp
    simpa only [norm_norm]
  · rw [← Real.rpow_le_rpow_iff lpNorm_nonneg hC (ENNReal.toReal_pos hp hp'),
      lpNorm_rel hf hp hp']
    exact h

lemma integrable_norm_pow (h : LpBound μ p f C) (n : ℕ)
    (hf : AEStronglyMeasurable (fun x => ‖f x‖) μ)
    (hn : n ≠ 0 := by decide) (hp : p = n := by norm_num) :
    Integrable (fun x => ‖f x‖ ^ n) μ := by
  subst p
  simpa using h.integrable_norm_rpow hf (by simp [hn]) (by simp)

lemma integral_norm_pow_le (h : LpBound μ p f C) (n : ℕ)
    (hn : n ≠ 0 := by decide) (hp : p = n := by norm_num) :
    (∫ x, ‖f x‖ ^ n ∂μ) ≤ C ^ n := by
  subst p
  simpa using h.integral_norm_rpow_le (by simp [hn]) (by simp)

lemma of_integral_norm_pow (n : ℕ) (hC : 0 ≤ C)
    (hi : Integrable (fun x => ‖f x‖ ^ n) μ)
    (h : (∫ x, ‖f x‖ ^ n ∂μ) ≤ C ^ n)
    (hn : n ≠ 0 := by decide) (hp : p = n := by norm_num) :
    LpBound μ p f C := by
  subst p
  apply of_integral_norm_rpow (by simp [hn]) (by simp) hC
  · simpa
  · simpa

lemma integrable (h : LpBound μ 1 f C) (hf : AEStronglyMeasurable f μ) :
    Integrable f μ := memLp_one_iff_integrable.mp (h.memLp hf)

lemma integral_norm_le (h : LpBound μ 1 f C) : (∫ x, ‖f x‖ ∂μ) ≤ C := by
  simpa only [pow_one] using h.integral_norm_pow_le 1

lemma norm_integral_le [NormedSpace ℝ E] (h : LpBound μ 1 f C) :
    ‖∫ x, f x ∂μ‖ ≤ C :=
  (norm_integral_le_integral_norm f).trans h.integral_norm_le

lemma integral_le {f : X → ℝ} (h : LpBound μ 1 f C) : (∫ x, f x ∂μ) ≤ C :=
  (le_abs_self _).trans h.norm_integral_le

lemma of_integral_norm (hi : Integrable (fun x => ‖f x‖) μ)
    (h : (∫ x, ‖f x‖ ∂μ) ≤ C) : LpBound μ 1 f C :=
  of_integral_norm_pow 1 ((integral_nonneg fun _ => norm_nonneg _).trans h)
    (by simpa) (by simpa)

lemma indicator {s : Set X} (h : LpBound (μ.restrict s) p f C) (hs : MeasurableSet s) :
    LpBound μ p (s.indicator f) C := by
  have hC := h.nonneg
  obtain ⟨g, hfg, hg, hle⟩ := h
  have bd : LpBound μ p (s.indicator g) C := by
    apply of_eLpNorm ((aestronglyMeasurable_indicator_iff hs).mpr hg.aestronglyMeasurable) hC
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    exact (of_memLp hg hle).eLpNorm_le hg.aestronglyMeasurable
  apply bd.mono_ae'
  filter_upwards [(ae_restrict_iff' hs).mp hfg] with x hx
  by_cases h : x ∈ s
  · simpa [h] using hx h
  · simp [h]

lemma majorant (h : LpBound μ p f C) :
    ∃ g : X → ℝ, Measurable g ∧ LpBound μ p g C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
  obtain ⟨g, hfg, hg, hle⟩ := h
  obtain ⟨u, hu, eq⟩ := hg.aestronglyMeasurable.aemeasurable
  refine ⟨u, hu, (of_memLp hg hle).congr_ae eq, ?_⟩
  filter_upwards [hfg, eq] with x hx hx' using hx.trans_eq hx'

/-- Fatou with no measurability assumptions. -/
lemma fatou {seq : ℕ → X → F} (hp : p ≠ 0) (h : ∀ n, LpBound μ p (seq n) C)
    (lim : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ liminf (fun n => ‖seq n x‖ₑ) atTop) :
    LpBound μ p f C := by
  choose u hm hu hseq using fun n => (h n).majorant
  let G (x : X) := liminf (fun n => ‖u n x‖ₑ) atTop
  have fin : ∀ᵐ x ∂μ, G x < ∞ :=
    ae_bdd_liminf_atTop_of_eLpNorm_bdd (R := C.toNNReal) hp fun n => (hu n).eLpNorm_le (hm n).aestronglyMeasurable
  have mG : Measurable G := Measurable.liminf fun n => (hm n).enorm
  let v (n : ℕ) (x : X) := (min (G x) ‖u n x‖ₑ).toReal
  have mv (n : ℕ) : AEStronglyMeasurable (v n) μ :=
    (mG.min (hm n).enorm).ennreal_toReal.aestronglyMeasurable
  have hv (n : ℕ) : LpBound μ p (v n) C := by
    apply (hu n).mono
    intro x
    rw [Real.norm_of_nonneg (show 0 ≤ v n x from ENNReal.toReal_nonneg), ← toReal_enorm]
    exact ENNReal.toReal_mono (by simp) (min_le_right ..)
  have hG : LpBound μ p (fun x => (G x).toReal) C := by
    apply of_eLpNorm mG.ennreal_toReal.aestronglyMeasurable (h 0).nonneg
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm mv _ mG.ennreal_toReal.aestronglyMeasurable ?_).trans
      (liminf_le_of_frequently_le (Frequently.of_forall fun n => (hv n).eLpNorm_le (mv n)))
    filter_upwards [fin] with x hx
    suffices ht : Tendsto (fun n => min (G x) ‖u n x‖ₑ) atTop (𝓝 (G x)) from
      (ENNReal.continuousAt_toReal hx.ne).tendsto.comp ht
    apply tendsto_order.2
    constructor
    · intro b hb
      filter_upwards [eventually_lt_of_lt_liminf hb] with n hn using lt_min hb hn
    · intro b hb
      exact Eventually.of_forall fun n => (min_le_left ..).trans_lt hb
  apply hG.mono_ae'
  filter_upwards [lim, fin, ae_all_iff.mpr hseq] with x hl hx hxu
  rw [← toReal_enorm]
  apply ENNReal.toReal_mono hx.ne
  refine hl.trans (liminf_le_liminf ?_)
  exact Eventually.of_forall fun n => enorm_le_iff_norm_le.mpr ((hxu n).trans (le_abs_self _))

lemma of_tendsto {seq : ℕ → X → F} (hp : p ≠ 0) (h : ∀ n, LpBound μ p (seq n) C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖seq n x‖) atTop (𝓝 ‖f x‖)) :
    LpBound μ p f C := by
  apply fatou hp h
  filter_upwards [lim] with x hx
  simp only [← ofReal_norm]
  exact (ENNReal.tendsto_ofReal hx).liminf_eq.ge

lemma of_exhaustion (s : ℕ → Set X) (hp : p ≠ 0) (hs : ∀ n, MeasurableSet (s n))
    (h : ∀ n, LpBound (μ.restrict (s n)) p f C)
    (hex : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n) :
    LpBound μ p f C := by
  apply of_tendsto hp fun n => (h n).indicator (hs n)
  filter_upwards [hex] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with n hn using congrArg (‖·‖) (indicator_of_mem hn f).symm

lemma of_compact [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {s : Set X}
    (hs : IsOpen s) (hp : p ≠ 0)
    (h : ∀ K : Set X, IsCompact K → K ⊆ s → LpBound (μ.restrict K) p f C) :
    LpBound (μ.restrict s) p f C := by
  have := hs.locallyCompactSpace
  let K (n : ℕ) := Subtype.val '' compactCovering s n
  have hc n : IsCompact (K n) :=
    (isCompact_compactCovering s n).image continuous_subtype_val
  apply of_exhaustion K hp fun n => (hc n).measurableSet
  · intro n
    have hk : K n ⊆ s := by
      rintro _ ⟨x, -, rfl⟩
      exact x.property
    rw [Measure.restrict_restrict_of_subset hk]
    exact h _ (hc n) hk
  · filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    obtain ⟨n, hn⟩ : ∃ n, (⟨x, hx⟩ : s) ∈ compactCovering s n :=
      mem_iUnion.mp (by rw [iUnion_compactCovering]; trivial)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨⟨x, hx⟩, compactCovering_subset s hm hn, rfl⟩

lemma of_map {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {φ : Y → X}
    (h : LpBound (ν.map φ) p f C) (hφ : AEMeasurable φ ν) :
    LpBound ν p (fun y => f (φ y)) C := by
  obtain ⟨g, mg, hg, hfg⟩ := h.majorant
  have bd : LpBound ν p (g ∘ φ) C := by
    apply of_eLpNorm ((mg.comp_aemeasurable hφ).aestronglyMeasurable) h.nonneg
    rw [← eLpNorm_map_measure mg.aestronglyMeasurable hφ]
    exact (hg.eLpNorm_le mg.aestronglyMeasurable)
  exact bd.mono_ae' (ae_of_ae_map hφ hfg)

lemma smul_measure (h : LpBound μ p f C) {c : ℝ} (hc : 0 ≤ c) :
    LpBound (ENNReal.ofReal c • μ) p f (c ^ p.toReal⁻¹ * C) := by
  obtain ⟨g, mg, hg, hfg⟩ := h.majorant
  have bd : LpBound (ENNReal.ofReal c • μ) p g (c ^ p.toReal⁻¹ * C) := by
    apply of_eLpNorm mg.aestronglyMeasurable (mul_nonneg (Real.rpow_nonneg hc _) h.nonneg)
    by_cases hc' : ENNReal.ofReal c = 0
    · simp [hc']
    rw [eLpNorm_smul_measure_of_ne_zero hc', smul_eq_mul, one_div, ENNReal.toReal_inv,
      ENNReal.ofReal_mul (Real.rpow_nonneg hc _), ENNReal.ofReal_rpow_of_nonneg hc (by positivity)]
    exact mul_le_mul_right (hg.eLpNorm_le mg.aestronglyMeasurable) _
  exact bd.mono_ae' (hfg.filter_mono (Measure.ae_smul_measure_le _))

end Yamabe.Uhlenbeck.Estimates.LpBound

end

end OAI
