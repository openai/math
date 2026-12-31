module

public import OAI.Probability.Langlands.Quantile
import OAI.Probability.Langlands.Call
import OAI.MeasureTheory.Langlands.Scheffe

/-!
# Convergence from call observations

Convergence of masses and calls implies quantile convergence at almost every rank.
Then variable-bound dominated convergence applies to integral limits.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

variable {ι : Type*} {l : Filter ι}

lemma ae_eventually_rank {m : ι → ℝ} {x : ℝ} (hm : Tendsto m l (𝓝 x)) :
    ∀ᵐ r : ℝ, ∀ᶠ i in l, r ∈ Ioo 0 (m i) ↔ r ∈ Ioo 0 x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) x)] with r hr
  rcases lt_or_gt_of_ne (show r ≠ x from hr) with h|h
  · filter_upwards [hm.eventually (eventually_gt_nhds h)] with i hi
    simp [h,hi]
  · filter_upwards [hm.eventually (eventually_lt_nhds h)] with i hi
    simp [h.not_gt,hi.not_gt]

variable {μ : ι → Measure ℝ} {ν : Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]

lemma ae_quantile_of_call
    (iμ : ∀ i, Integrable id (μ i)) (iν : Integrable id ν)
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hc : ∀ t : ℚ, Tendsto (fun i ↦ callPayoff (μ i) t) l (𝓝 (callPayoff ν t))) :
    ∀ᵐ r : ℝ, Tendsto (fun i ↦ quantile (μ i) r) l (𝓝 (quantile ν r)) := by
  have avoid (t : ℚ) : ∀ᵐ r : ℝ, r ≠ ν.real (Iic t) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ae_all_iff.mpr avoid, ae_eventually_rank hm] with r hr hr'
  by_cases hr0 : r ∈ Ioo 0 (ν.real univ)
  swap
  · rw [quantile_of_notMem hr0]
    exact tendsto_const_nhds.congr' (hr'.mono fun i hi ↦
      (quantile_of_notMem (hi.not.mpr hr0)).symm)
  let s (a b : ℚ) (ρ : Measure ℝ) := ρ.real univ + slope (callPayoff ρ) a b
  have bd {a b : ℚ} (hab : (a:ℝ) < b) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
      (h : Integrable id ρ) : ρ.real (Iic a) ≤ s a b ρ ∧ s a b ρ ≤ ρ.real (Iic b) := by
    rw [real_Iic, real_Iic, sub_eq_add_neg, sub_eq_add_neg]
    exact ⟨by unfold s; gcongr; exact (callSecants_callPayoff h).slope_lower hab,
      by unfold s; gcongr; exact (callSecants_callPayoff h).slope_upper hab⟩
  have hs (a b : ℚ) : Tendsto (fun i ↦ s a b (μ i)) l (𝓝 (s a b ν)) := by
    simp_rw [s,slope_def_field]
    exact hm.add (((hc b).sub (hc a)).div_const _)
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨a,hxa,ha⟩ := exists_rat_btwn hx
    obtain ⟨b,hab,hb⟩ := exists_rat_btwn ha
    have h := (bd hab iν).2.trans_lt ((lt_quantile_iff hr0).mp hb)
    filter_upwards [hr',(hs a b).eventually (eventually_lt_nhds h)] with i hi hi'
    exact hxa.trans ((lt_quantile_iff (hi.mpr hr0)).mpr ((bd hab (iμ i)).1.trans_lt hi'))
  · obtain ⟨b,hb,hbx⟩ := exists_rat_btwn hx
    obtain ⟨a,ha,hab⟩ := exists_rat_btwn hb
    have h := (((quantile_le_iff hr0).mp ha.le).lt_of_ne (hr a)).trans_le (bd hab iν).1
    filter_upwards [hr',(hs a b).eventually (eventually_gt_nhds h)] with i hi hi'
    exact ((quantile_le_iff (hi.mpr hr0)).mpr (hi'.le.trans (bd hab (iμ i)).2)).trans_lt hbx

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- Integral test pulled back on ranks, zero outside. -/
def qTest (ν : Measure ℝ) (f : ℝ → E) : ℝ → E :=
  (Ioo 0 (ν.real univ)).indicator (fun r ↦ f (quantile ν r))

lemma integrable_qTest (h : Integrable f ν) : Integrable (qTest ν f) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr (((quantile_mp ν).integrable_comp h.1).mpr h)

lemma integral_qTest [NormedSpace ℝ E] (h : AEStronglyMeasurable f ν) :
    (∫ r, qTest ν f r) = ∫ x, f x ∂ν := by
  rw [qTest, integral_indicator measurableSet_Ioo,
    ← integral_map (measurable_quantile ν).aemeasurable, quantile_map]
  rwa [quantile_map]

lemma bound_qTest {g : ℝ → ℝ} (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ g x) :
    ∀ᵐ r : ℝ, ‖qTest ν f r‖ ≤ qTest ν g r := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    ((quantile_mp ν).quasiMeasurePreserving.ae h)] with r hr
  by_cases h' : r ∈ Ioo 0 (ν.real univ)
  · simpa [qTest,h'] using hr h'
  simp [qTest,h']

omit [∀ i, IsFiniteMeasure (μ i)] in
lemma ae_qTest
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hq : ∀ᵐ r : ℝ, Tendsto (fun i ↦ quantile (μ i) r) l (𝓝 (quantile ν r)))
    (cf : ∀ᵐ x ∂ν, ContinuousAt f x) :
    ∀ᵐ r : ℝ, Tendsto (fun i ↦ qTest (μ i) f r) l (𝓝 (qTest ν f r)) := by
  filter_upwards [ae_eventually_rank hm, hq, (ae_restrict_iff' measurableSet_Ioo).mp
    ((quantile_mp ν).quasiMeasurePreserving.ae cf)] with r hr hqr cr
  unfold qTest
  by_cases h : r ∈ Ioo 0 (ν.real univ)
  · rw [indicator_of_mem h]
    exact ((cr h).tendsto.comp hqr).congr' (hr.mono fun i hi ↦ (indicator_of_mem (hi.mpr h) _).symm)
  rw [indicator_of_notMem h]
  exact tendsto_const_nhds.congr' (hr.mono fun i hi ↦ (indicator_of_notMem (hi.not.mpr h) _).symm)

lemma countable_filter_call {z : ι → ℝ} {b : ℝ}
    (iμ : ∀ i, Integrable id (μ i)) (iν : Integrable id ν)
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hc : ∀ t : ℚ, Tendsto (fun i ↦ callPayoff (μ i) t) l (𝓝 (callPayoff ν t)))
    (hz : Tendsto z l (𝓝 b)) :
    ∃ k : Filter ι, l ≤ k ∧ k.IsCountablyGenerated ∧
      Tendsto (fun i ↦ (μ i).real univ) k (𝓝 (ν.real univ)) ∧
      (∀ᵐ r : ℝ, Tendsto (fun i ↦ quantile (μ i) r) k (𝓝 (quantile ν r))) ∧
      Tendsto z k (𝓝 b) := by
  let O (ρ : Measure ℝ) (y : ℝ) := (ρ.real univ, (fun t : ℚ ↦ callPayoff ρ t), y)
  have ht : Tendsto (fun i ↦ O (μ i) (z i)) l (𝓝 (O ν b)) :=
    hm.prodMk_nhds ((tendsto_pi_nhds.mpr hc).prodMk_nhds hz)
  let k := comap (fun i ↦ O (μ i) (z i)) (𝓝 (O ν b))
  have ht' : Tendsto (fun i ↦ O (μ i) (z i)) k (𝓝 (O ν b)) := tendsto_comap
  exact ⟨k, ht.le_comap, by unfold k; infer_instance, ht'.fst_nhds,
    ae_quantile_of_call iμ iν ht'.fst_nhds (tendsto_pi_nhds.mp ht'.snd_nhds.fst_nhds),
    ht'.snd_nhds.snd_nhds⟩

variable [NormedSpace ℝ E] {g : ℝ → ℝ}

lemma tendsto_integral_of_quantile [l.IsCountablyGenerated]
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hq : ∀ᵐ r : ℝ, Tendsto (fun i ↦ quantile (μ i) r) l (𝓝 (quantile ν r)))
    (cf : ∀ᵐ x ∂ν, ContinuousAt f x) (cg : ∀ᵐ x ∂ν, ContinuousAt g x)
    (ifμ : ∀ i, Integrable f (μ i)) (ifν : Integrable f ν)
    (igμ : ∀ i, Integrable g (μ i)) (igν : Integrable g ν)
    (bd : ∀ i, ∀ᵐ x ∂μ i, ‖f x‖ ≤ g x)
    (hg : Tendsto (fun i ↦ ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  rw [← integral_qTest ifν.1]
  refine (tendsto_integral_variable_bound (fun i ↦ integrable_qTest (ifμ i))
    (integrable_qTest ifν) (fun i ↦ integrable_qTest (igμ i)) (integrable_qTest igν)
    (.of_forall fun i ↦ bound_qTest (bd i)) (ae_qTest hm hq cf) (ae_qTest hm hq cg)
    ?_).congr (fun i ↦ integral_qTest (ifμ i).1)
  rw [integral_qTest igν.1]
  exact hg.congr (fun i ↦ (integral_qTest (igμ i).1).symm)

lemma tendsto_integral_of_call
    (iμ : ∀ i, Integrable id (μ i)) (iν : Integrable id ν)
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hc : ∀ t : ℚ, Tendsto (fun i ↦ callPayoff (μ i) t) l (𝓝 (callPayoff ν t)))
    (cf : ∀ᵐ x ∂ν, ContinuousAt f x) (cg : ∀ᵐ x ∂ν, ContinuousAt g x)
    (ifμ : ∀ i, Integrable f (μ i)) (ifν : Integrable f ν)
    (igμ : ∀ i, Integrable g (μ i)) (igν : Integrable g ν)
    (bd : ∀ i, ∀ᵐ x ∂μ i, ‖f x‖ ≤ g x)
    (hg : Tendsto (fun i ↦ ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨k, hlk, hk, hm', hq', hg'⟩ := countable_filter_call iμ iν hm hc hg
  exact (tendsto_integral_of_quantile hm' hq' cf cg ifμ ifν igμ igν bd hg').mono_left hlk

lemma tendsto_integral_of_quantile_growth [l.IsCountablyGenerated]
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hq : ∀ᵐ r : ℝ, Tendsto (fun i ↦ quantile (μ i) r) l (𝓝 (quantile ν r)))
    (cf : Continuous f) (cg : Continuous g) {C : ℝ} (bd : ∀ x, ‖f x‖ ≤ C * (1 + g x))
    (igμ : ∀ i, Integrable g (μ i)) (igν : Integrable g ν)
    (hg : Tendsto (fun i ↦ ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  let G x := C * (1 + g x)
  have cG : Continuous G := by unfold G; fun_prop
  have iG {ρ : Measure ℝ} [IsFiniteMeasure ρ] (ig : Integrable g ρ) : Integrable G ρ :=
    ((integrable_const 1).add ig).const_mul _
  have it {ρ : Measure ℝ} [IsFiniteMeasure ρ] (ig : Integrable g ρ) : Integrable f ρ :=
    (iG ig).mono' cf.aestronglyMeasurable (.of_forall bd)
  refine tendsto_integral_of_quantile hm hq (.of_forall fun _ ↦ cf.continuousAt)
    (.of_forall fun _ ↦ cG.continuousAt) (fun i ↦ it (igμ i)) (it igν)
    (fun i ↦ iG (igμ i)) (iG igν) (fun _ ↦ .of_forall bd) ?_
  have eq {ρ : Measure ℝ} [IsFiniteMeasure ρ] (ig : Integrable g ρ) :
      (∫ x, G x ∂ρ) = C * (ρ.real univ + ∫ x, g x ∂ρ) := by
    unfold G
    rw [integral_const_mul, integral_add (integrable_const _) ig, integral_const,
      smul_eq_mul, mul_one]
  rw [eq igν]
  exact ((hm.add hg).const_mul C).congr (fun i ↦ (eq (igμ i)).symm)

lemma tendsto_integral_of_call_growth
    (iμ : ∀ i, Integrable id (μ i)) (iν : Integrable id ν)
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hc : ∀ t : ℚ, Tendsto (fun i ↦ callPayoff (μ i) t) l (𝓝 (callPayoff ν t)))
    (cf : Continuous f) (cg : Continuous g) {C : ℝ} (bd : ∀ x, ‖f x‖ ≤ C * (1 + g x))
    (igμ : ∀ i, Integrable g (μ i)) (igν : Integrable g ν)
    (hg : Tendsto (fun i ↦ ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨k, hlk, hk, hm', hq', hg'⟩ := countable_filter_call iμ iν hm hc hg
  exact (tendsto_integral_of_quantile_growth hm' hq' cf cg bd igμ igν hg').mono_left hlk

lemma tendsto_integral_of_call_sq
    (iμ : ∀ i, Integrable (fun x ↦ x ^ 2) (μ i)) (iν : Integrable (fun x ↦ x ^ 2) ν)
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hc : ∀ t : ℝ, Tendsto (fun i ↦ callPayoff (μ i) t) l (𝓝 (callPayoff ν t)))
    (hs : Tendsto (fun i ↦ ∫ x, x ^ 2 ∂μ i) l (𝓝 (∫ x, x ^ 2 ∂ν)))
    (cf : Continuous f) {C : ℝ} (bd : ∀ x, ‖f x‖ ≤ C * (1 + x ^ 2)) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  have it {ρ : Measure ℝ} [IsFiniteMeasure ρ] (h : Integrable (fun x ↦ x ^ 2) ρ) :
      Integrable id ρ := by
    refine ((integrable_const 1).add h).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    change ‖x‖ ≤ 1 + x ^ 2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)], by nlinarith [sq_nonneg (x-1)]⟩
  exact tendsto_integral_of_call_growth (fun i ↦ it (iμ i)) (it iν) hm (fun t ↦ hc t)
    cf (g := fun x ↦ x ^ 2) (by fun_prop) bd iμ iν hs

omit [NormedSpace ℝ E] in
lemma integrable_compact_law {s : Set ℝ} (hs : IsCompact s) (h : ∀ᵐ x ∂ν, x ∈ s)
    (cf : Continuous f) : Integrable f ν := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn cf.continuousOn
  exact (integrable_const C).mono' cf.aestronglyMeasurable (h.mono hC)

lemma tendsto_integral_of_call_compact {s : Set ℝ} (hs : IsCompact s)
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hm : Tendsto (fun i ↦ (μ i).real univ) l (𝓝 (ν.real univ)))
    (hc : ∀ t : ℝ, Tendsto (fun i ↦ callPayoff (μ i) t) l (𝓝 (callPayoff ν t)))
    (cf : Continuous f) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn cf.continuousOn
  refine tendsto_integral_of_call (fun i ↦ integrable_compact_law hs (hμ i) continuous_id)
    (integrable_compact_law hs hν continuous_id) hm (fun t ↦ hc t)
    (.of_forall fun _ ↦ cf.continuousAt) (.of_forall fun _ ↦ continuousAt_const)
    (fun i ↦ integrable_compact_law hs (hμ i) cf) (integrable_compact_law hs hν cf)
    (fun _ ↦ integrable_const C) (integrable_const C) (fun i ↦ (hμ i).mono hC) ?_
  simp_rw [integral_const,smul_eq_mul]
  exact hm.mul_const C

end OAI.Probability.Langlands
