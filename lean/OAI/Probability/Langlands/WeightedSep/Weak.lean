module

public import OAI.Probability.Langlands.WeightedSep.Gaussian
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Stable Gaussian estimates

On standardized pairs: near the product Gaussian in the weak topology,
the moment and comparison estimates needed in weighted separation.
-/

namespace OAI.Probability.Langlands.WeightedSep

open ProbabilityTheory MeasureTheory Real Set Filter Topology

local notation "γ" => gaussianReal 0 1

variable {ε s : ℝ}

@[expose] public noncomputable def gaussianPair : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨Measure.prod γ γ, inferInstance⟩

public structure BaseStats (μ : Measure (ℝ × ℝ)) (ε : ℝ) : Prop where
  score : (∫ p, (clip p.1)^2 ∂μ) ≤ 1
  score_exchange : 1.98 ≤ ∫ p, (clip p.1 - clip p.2)^2 ∂μ
  bit : |μ.real {p | 0 < p.1} - 1/2| ≤ ε
  bit_exchange : 1/2 - ε ≤ μ.real {p | ¬ (0 < p.1 ↔ 0 < p.2)}

public structure CompareStats (μ : Measure (ℝ × ℝ)) (s ε δ : ℝ) : Prop where
  score : (∫ p, (clip p.1 - clip (landmark s p))^2 ∂μ) ≤ s^2/(1+s^2) + ε
  bit : μ.real {p | ¬ (0 < p.1 ↔ 0 < landmark s p)} ≤ arctan s / π + ε
  small : μ.real {p | |landmark s p| ≤ δ} ≤ ε

local instance : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero

local notation "G" => gaussianPair.toMeasure

private lemma clip_limit {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun μ : ProbabilityMeasure _ =>
      ∫ p, (clip p.1 - clip (f p))^2 ∂μ.toMeasure)
      (𝓝 gaussianPair) (𝓝 (∫ p, (clip p.1 - clip (f p))^2 ∂G)) := by
  have hc : Continuous fun p => (clip p.1 - clip (f p))^2 :=
    ((clip_cont.comp continuous_fst).sub (clip_cont.comp hf)).pow _
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id
    (.ofNormedAddCommGroup _ hc (40^2) ?_)
  intro p
  rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]
  exact (abs_sub ..).trans (by linarith [clip_abs_le p.1, clip_abs_le (f p), le_abs_self (40:ℝ)])

private abbrev NullBd (S : Set (ℝ × ℝ)) := G (frontier S) = 0

private lemma near {S} (h : NullBd S) (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝 gaussianPair, |μ.toMeasure.real S - (G).real S| ≤ ε := by
  have lim : Tendsto (fun μ : ProbabilityMeasure _ => μ.toMeasure.real S)
      (𝓝 gaussianPair) (𝓝 ((G).real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tendsto_id h)
  filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with μ h
  exact h.le

private lemma pos_bd {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hz : G {p | f p = 0} = 0) :
    NullBd {p | 0 < f p} := by
  refine measure_mono_null (frontier_lt_subset_eq continuous_const hf) ?_
  simpa only [eq_comm] using hz

private lemma fst_bd : NullBd {p | 0 < p.1} := by
  apply pos_bd continuous_fst
  rw [show {p : ℝ × ℝ | p.1 = 0} = {0} ×ˢ univ by ext; simp]
  change Measure.prod γ γ _ = _
  simp

private lemma snd_bd : NullBd {p | 0 < p.2} := by
  apply pos_bd continuous_snd
  rw [show {p : ℝ × ℝ | p.2 = 0} = univ ×ˢ {0} by ext; simp]
  change Measure.prod γ γ _ = _
  simp

private lemma mismatch_bd {f : ℝ × ℝ → ℝ} (h : NullBd {p | 0 < f p}) :
    NullBd {p | ¬ (0 < p.1 ↔ 0 < f p)} := by
  have neg {A} (h : NullBd A) : NullBd Aᶜ := by simpa [NullBd] using h
  have or {A B} (ha : NullBd A) (hb : NullBd B) : NullBd (A ∪ B) :=
    measure_mono_null (frontier_union_subset ..) (measure_union_null
      (measure_mono_null inter_subset_left ha)
      (measure_mono_null inter_subset_right hb))
  -- mismatch = (A ∪ B) ∩ (Aᶜ ∪ Bᶜ)
  convert neg (or (neg (or fst_bd h)) (neg (or (neg fst_bd) (neg h)))) using 1
  ext; simp only [mem_ofPred, mem_union, mem_compl_iff]; tauto

public theorem base_near (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝 gaussianPair, BaseStats μ.toMeasure ε := by
  have lim := clip_limit (continuous_const (y := 0))
  simp only [clip_zero, sub_zero] at lim
  have upper : (∫ p, (clip p.1)^2 ∂G) < 1 := by
    change (∫ p, (clip p.1)^2 ∂Measure.prod γ γ) < 1
    rw [integral_fun_fst (f := fun x => clip x ^ 2)]
    simpa using clip_upper
  filter_upwards [lim.eventually (ge_mem_nhds upper),
    (clip_limit continuous_snd).eventually
      (le_mem_nhds (show 1.98 < (∫ p, (clip p.1 - clip p.2)^2 ∂G) from clip_exchange)),
    near fst_bd hε, near (mismatch_bd snd_bd) hε] with μ hs he hb hd
  refine ⟨hs, he, ?_, ?_⟩
  · have e : (G).real {p | 0 < p.1} = (γ).real (Ioi 0) := by
      rw [show {p : ℝ × ℝ | 0 < p.1} = Ioi 0 ×ˢ univ by ext; simp]
      change (Measure.prod γ γ).real _ = _
      simp [measureReal_def]
    rwa [← sign_half, ← e]
  · have e : (G).real {p | ¬ (0 < p.1 ↔ 0 < p.2)} = 1/2 := sign_exchange
    linarith only [e, (abs_le.mp hd).1]

private lemma small_near (s : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ μ in 𝓝 gaussianPair, μ.toMeasure.real {p | |landmark s p| ≤ δ} ≤ ε := by
  let S (n : ℕ) := {p | |landmark s p| ≤ 1 / (n+1)}
  have hc (n) : IsClosed (S n) := isClosed_le (landmark_cont s).abs continuous_const
  have hm : Antitone S := by
    intro i j h p hp
    simp only [S, mem_ofPred] at hp ⊢
    exact hp.trans (by gcongr)
  have h : G (⋂ n, S n) = 0 := by
    refine measure_mono_null ?_ (show G {p | landmark s p = 0} = 0 from landmark_null s)
    intro p hp
    have ht : |landmark s p| ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (mem_iInter.mp hp)
    exact abs_eq_zero.mp (le_antisymm ht (abs_nonneg _))
  have lim := tendsto_measure_iInter_atTop (μ := G)
    (fun n => (hc n).measurableSet.nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  rw [h] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (μ := gaussianPair) tendsto_id (hc n)
  refine ⟨1 / (n+1), by positivity, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hu.trans_lt hn)] with μ hμ
  exact ENNReal.toReal_le_of_le_ofReal hε.le hμ.le

public theorem compare_near (hs : 0 < s) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ μ in 𝓝 gaussianPair, CompareStats μ.toMeasure s ε δ := by
  obtain ⟨δ, hδ, hsmall⟩ := small_near s hε
  refine ⟨δ, hδ, ?_⟩
  have hb := near (mismatch_bd (pos_bd (landmark_cont s) (landmark_null s))) hε
  have e : (G).real {p | ¬ (0 < p.1 ↔ 0 < landmark s p)} = arctan s / π :=
    sign_landmark hs.le
  rw [e] at hb
  have h : (∫ p, (clip p.1 - clip (landmark s p))^2 ∂G) < s^2/(1+s^2) + ε :=
    (clip_landmark hs).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [(clip_limit (landmark_cont s)).eventually (ge_mem_nhds h),
    hb, hsmall] with μ h₁ h₂ h₃
  exact ⟨h₁, by linarith only [(abs_le.mp h₂).2], h₃⟩

@[expose] public noncomputable def standardize (n m : ℕ) :=
  Prod.map (fun x : ℝ => (√n)⁻¹ * x) (fun x : ℝ => (√m)⁻¹ * x)

private lemma map_scale {n : ℕ} (hn : 0 < n) :
    Measure.map (fun x => (√n)⁻¹ * x) (gaussianReal 0 n) = γ := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow, sq_sqrt (Nat.cast_nonneg n),
    NNReal.coe_natCast, NNReal.coe_one]
  exact inv_mul_cancel₀ (by positivity)

/-- Transfer any weak neighborhood of the standardized pair to sufficiently
accurate input laws in Lévy-Prokhorov distance. -/
public theorem standardize_near {P : Measure (ℝ × ℝ) → Prop}
    (hp : ∀ᶠ μ in 𝓝 gaussianPair, P μ.toMeasure)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ δ > 0, ∀ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ →
      levyProkhorovDist μ ((gaussianReal 0 n).prod (gaussianReal 0 m)) ≤ δ →
      P (μ.map (standardize n m)) := by
  let ν : ProbabilityMeasure (ℝ × ℝ) :=
    ⟨(gaussianReal 0 n).prod (gaussianReal 0 m), inferInstance⟩
  have hc : Continuous (standardize n m) := by unfold standardize Prod.map; fun_prop
  have e : ν.map (standardize n m) = gaussianPair := by
    apply Subtype.ext
    change Measure.map (standardize n m) ((gaussianReal 0 n).prod (gaussianReal 0 m)) =
      Measure.prod γ γ
    rw [standardize, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      map_scale hn, map_scale hm]
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ × ℝ)
  have h : Tendsto H.symm (𝓝 (H ν)) (𝓝 ν) := by
    simpa using H.symm.continuous.tendsto (H ν)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
  rw [e] at ht
  obtain ⟨δ, hd, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht.eventually hp)
  exact ⟨δ, hd, fun μ hμ hm => @hδ (H ⟨μ,hμ⟩) hm⟩

end OAI.Probability.Langlands.WeightedSep
