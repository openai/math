module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Prokhorov


open Filter Set Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Wiener

section Extension

/-- Kolmogorov extension theorem for real-valued processes. -/
public theorem extend_real {T : Type*} (p : (I : Finset T) → Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (p I)] (hp : IsProjectiveMeasureFamily (α := fun _ : T => ℝ) p) :
    ∃ μ : Measure (T → ℝ), IsProjectiveLimit μ p := by
  classical
  let : MeasurableSpace (T → EReal) := borel _
  have : BorelSpace (T → EReal) := ⟨rfl⟩
  let base (I : Finset T) : ProbabilityMeasure (I → ℝ) := ⟨p I, inferInstance⟩
  let pad (I : Finset T) (x : I → ℝ) (t : T) : EReal :=
    if h : t ∈ I then (x ⟨t, h⟩ : EReal) else 0
  have hc (I : Finset T) : Measurable (pad I) := by
    apply Continuous.measurable (continuous_pi fun t => ?_)
    unfold pad
    split_ifs
    · exact continuous_coe_real_ereal.comp (continuous_apply _)
    · exact continuous_const
  let net (I : Finset T) := (base I).map (pad I)
  obtain ⟨q, hq⟩ : ∃ q, MapClusterPt q atTop net := by
    exact exists_clusterPt_of_compactSpace _
  let get (f : T → EReal) (t : T) := (f t).toReal
  have get_m : Measurable get := Measurable.of_eval fun t =>
    (continuous_apply t).measurable.ereal_toReal
  refine ⟨(q : Measure _).map get, fun I => ?_⟩
  let toE (f : I → ℝ) (i : I) : EReal := f i
  have tm : Measurable toE := by unfold toE; fun_prop
  have cr : Continuous (I.restrict (π := fun _ => EReal)) := I.continuous_restrict
  have key : q.map I.restrict = (base I).map toE := by
    have hcq := hq.continuousAt_comp (ProbabilityMeasure.continuous_map cr).continuousAt
    refine mem_singleton_iff.mp <| isClosed_singleton.mem_of_mapClusterPt hcq ?_
    filter_upwards [eventually_ge_atTop I] with J h
    apply mem_singleton_iff.mpr
    symm
    apply Subtype.ext
    change (p I).map toE = ((p J).map (pad J)).map _
    rw [hp J I h, Measure.map_map tm (Finset.measurable_restrict₂ _),
      Measure.map_map cr.measurable (hc _)]
    congr 1
    ext f i
    simp [Finset.restrict, Finset.restrict₂, toE, pad, h i.property]
  let read (f : I → EReal) (i : I) := (f i).toReal
  have rm : Measurable read := by unfold read; fun_prop
  have key' : (q : Measure (T → EReal)).map I.restrict = (p I).map toE := congrArg Subtype.val key
  rw [Measure.map_map I.measurable_restrict get_m,
    show I.restrict ∘ get = read ∘ I.restrict from rfl, ← Measure.map_map rm cr.measurable,
    key', Measure.map_map rm tm]
  simp [Function.comp_def, read, toE]

end Extension

public lemma scaled (t : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => √(t : ℝ) * x) = gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  exact Real.sq_sqrt t.coe_nonneg

lemma tail_moment (p : ℕ) (hp : p ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ≥0) (b : ℝ), 0 < b →
      (gaussianReal 0 t).real {x | b < ‖x‖} ≤ M * (t : ℝ) ^ p / b ^ (2*p) := by
  refine ⟨∫ x, ‖x‖ ^ (2*p) ∂(gaussianReal 0 1),
    integral_nonneg (fun x => by positivity), fun t b hb => ?_⟩
  rw [le_div_iff₀' (by positivity)]
  have m : MemLp id ((2*p : ℕ) : ℝ≥0∞) (gaussianReal 0 t) := by
    simpa using (memLp_id_gaussianReal (((2*p : ℕ) : ℝ≥0)))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    _ ≤ ∫ x, ‖x‖ ^ (2*p) ∂(gaussianReal 0 t) :=
      mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x => by apply pow_nonneg; positivity)
        (m.integrable_norm_pow (by positivity)) _
    _ = _ := by
      rw [← scaled, integral_map (by fun_prop) (by fun_prop), mul_comm _ (_^p), ← integral_const_mul]
      simp [norm_mul, mul_pow, pow_mul, Real.sq_sqrt]
  exact fun x hx => pow_le_pow_left₀ hb.le hx.le _

section Regularize

def mesh (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range (4^n)).image fun i : ℕ => (i : ℝ≥0) / 2^n

lemma mesh_card (n : ℕ) : (mesh n).card ≤ 4^n :=
  Finset.card_image_le.trans (le_of_eq (Finset.card_range _))

def sample (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ⌊t * 2^n⌋₊ / (2 : ℝ≥0)^n

lemma sampled {n : ℕ} {t : ℝ≥0} (ht : t < 2^n) : sample n t ∈ mesh n := by
  apply Finset.mem_image_of_mem
  rw [Finset.mem_range, Nat.floor_lt (by positivity)]
  push_cast
  calc
    _ < _ := mul_lt_mul_of_pos_right ht (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

lemma sample_near (n : ℕ) (t : ℝ≥0) : dist (sample n t) t ≤ 1 / (2 : ℝ)^n := by
  have l := Nat.floor_le (show 0 ≤ t * 2^n by positivity)
  have r := Nat.lt_floor_add_one (t * 2^n)
  rw [← NNReal.coe_le_coe] at l
  rw [← NNReal.coe_lt_coe] at r
  rw [NNReal.dist_eq, abs_le, sample]
  push_cast at *
  constructor <;> field_simp <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private def rate : ℝ := 15/16

-- Compare all close pairs across successive meshes. The power in
-- the Gaussian tail bound is high enough that even taking an indiscriminate
-- union bound is fine. Include one extra test point z arbitrary but fixed.
lemma chaining (hB : IsPreBrownianReal B P) (z : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ∈ mesh n,
      ∀ s ∈ insert z (mesh n ∪ mesh (n+1)), dist t s ≤ 3 / (2:ℝ)^n →
      dist (B t ω) (B s ω) ≤ rate ^ n := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨M, hM, ht⟩ := tail_moment 6 (by decide)
  let pairs (n : ℕ) :=
    ((mesh n) ×ˢ insert z (mesh n ∪ mesh (n+1))).filter fun p =>
      dist p.1 p.2 ≤ 3 / (2:ℝ)^n
  let bad (n : ℕ) (p : ℝ≥0 × ℝ≥0) := {ω | rate ^ n < dist (B p.1 ω) (B p.2 ω)}
  let event n := ⋃ p ∈ pairs n, bad n p
  suffices sum : Summable (fun n => P.real (event n)) by
    have s := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) sum
    simp only [ofReal_measureReal (measure_ne_top P _)] at s
    filter_upwards [ae_eventually_notMem (s ▸ ENNReal.ofReal_ne_top)] with ω h
    filter_upwards [h] with n hn t ht u hu near
    exact not_lt.mp fun l => hn (mem_iUnion₂.mpr
      ⟨(t, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hu⟩, near⟩, l⟩)
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ <|
    (summable_geometric_of_lt_one
      (show 0 ≤ ((4:ℝ) * 4) / (2^6 * rate ^ (2*6)) by norm_num [rate]) (by norm_num [rate])).mul_left
      (6 * M * 3^6)
  intro n
  have card : (pairs n).card ≤ 4^n * (6 * 4^n) := by
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_product]
    apply Nat.mul_le_mul (mesh_card n)
    refine (Finset.card_insert_le _ _).trans ?_
    have a := Finset.card_union_le (mesh n) (mesh (n+1))
    have c := mesh_card (n+1)
    rw [pow_succ] at c
    have d := mesh_card n
    have : 0 < 4^n := pow_pos (by decide) _
    omega
  have rp : 0 < rate^n := pow_pos (by norm_num [rate]) _
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ pairs n, M * (3 / 2^n)^6 / (rate^n)^(2*6) := by
      apply Finset.sum_le_sum
      intro p hp
      exact ((hB.hasLaw_sub p.1 p.2).measureReal_eq
        (p := fun x => rate^n < ‖x‖) (measurableSet_lt measurable_const (by fun_prop))).le.trans
        ((ht _ _ rp).trans (by gcongr; exact (Finset.mem_filter.mp hp).2))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right
        (show ((pairs n).card : ℝ) ≤ 4^n * (6*4^n) by exact_mod_cast card)
        (by positivity)).trans
      exact le_of_eq (by
        simp only [mul_pow, div_pow]
        rw [pow_right_comm (2:ℝ) 6 n, pow_right_comm rate (2*6) n]
        generalize (2:ℝ)^n = x
        generalize rate^n = y
        ring)

lemma rate1 : rate < 1 := by norm_num [rate]

def raw (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :=
  limUnder atTop fun n => B (sample n t) ω

lemma geo {f : ℕ → ℝ} (n : ℕ) (h : ∀ m ≥ n, dist (f m) (f (m+1)) ≤ rate^m) :
    dist (f n) (limUnder atTop f) ≤ rate^n / (1 - rate) := by
  have h' (i : ℕ) : dist (f (i+n)) (f (i+1+n)) ≤ rate^n * rate^i := by
    rw [mul_comm, ← pow_add, add_right_comm i]
    exact h _ le_add_self
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric rate (rate^n) (f := fun i => f (i+n)) rate1 h')
  rw [((tendsto_add_atTop_iff_nat n).mp ha).limUnder_eq]
  simpa using dist_le_of_le_geometric_of_tendsto _ _ rate1 h' ha 0

lemma eventually_large (t : ℝ≥0) : ∀ᶠ n : ℕ in atTop, t < 2^n :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0) < 2)).eventually
    (eventually_gt_atTop _)

lemma rate_lim : Tendsto (fun n : ℕ => rate^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [rate]) rate1

lemma regular (hB : IsPreBrownianReal B P) : ∀ᵐ ω ∂P, Continuous (raw B ω) := by
  filter_upwards [chaining hB 0] with ω h
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  have close (n : ℕ) (hn' : N ≤ n) (s : ℝ≥0) (hs : s < 2^n) :
      dist (B (sample n s) ω) (raw B ω s) ≤ rate^n / (1-rate) := by
    apply geo (f := fun m => B (sample m s) ω)
    intro m hm
    apply hn m (hn'.trans hm) _
      (sampled (hs.trans_le (pow_le_pow_right₀ (by norm_num) hm)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (sampled (hs.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))))
    · exact (dist_triangle_right _ _ s).trans
        ((add_le_add (sample_near _ _) (sample_near _ _)).trans (by
          rw [pow_succ]; field_simp; norm_num))
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, ge, large, small⟩ := ((eventually_ge_atTop N).and
    ((eventually_large t).and (rate_lim.eventually
      (gt_mem_nhds (by positivity : 0 < ε/33))))).exists
  filter_upwards [gt_mem_nhds large, ball_mem_nhds t (by positivity : 0 < 1/(2:ℝ)^n)]
    with s hs near
  have mid := hn n ge _ (sampled hs) _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (sampled large)))
    ((dist_triangle4 _ s t _).trans (by
      rw [dist_comm t]
      exact (add_le_add (add_le_add (sample_near _ _) (mem_ball.mp near).le)
        (sample_near _ _)).trans (le_of_eq (by ring))))
  refine (dist_triangle4 _ (B (sample n s) ω) (B (sample n t) ω) _).trans_lt ?_
  rw [dist_comm (raw B ω s)]
  refine (add_le_add (add_le_add (close n ge s hs) mid) (close n ge t large)).trans_lt ?_
  unfold rate at *
  linear_combination 33 * small

lemma version (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, raw B ω t = B t ω := by
  filter_upwards [chaining hB t] with ω h
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ rate_lim
  filter_upwards [h, eventually_large t] with n hn hnt
  exact hn _ (sampled hnt) t (Finset.mem_insert_self _ _)
    ((sample_near _ _).trans (by gcongr; norm_num))

end Regularize

-- Like the dense evaluation technique in PeriodBounds.SurfaceEnergy.MetricVelocity (MD and Q).
open TopologicalSpace

public lemma dense_embed :
    MeasurableEmbedding (fun ω : Axis => fun n => ω (denseSeq ℝ≥0 n)) := by
  refine (show Measurable _ from ?_).measurableEmbedding ?_
  · exact Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  · intro f g h
    exact DFunLike.coe_injective ((denseRange_denseSeq _).equalizer f.continuous g.continuous h)

open ProbabilityTheory.BrownianReal

lemma exists_raw : ∃ P : Measure (ℝ≥0 → ℝ),
    IsPreBrownianReal (fun t ω => ω t) P := by
  obtain ⟨P, h⟩ := extend_real projectiveFamily isProjectiveMeasureFamily_projectiveFamily
  exact ⟨P, ⟨fun I => ⟨I.measurable_restrict.aemeasurable, h I⟩⟩⟩

variable {P Q : Measure Axis}

public lemma Law.process (h : Law P) : IsPreBrownianReal (fun t ω => ω t) P :=
  (show IsBrownianReal _ _ from h).toIsPreBrownianReal

public lemma Law.prob (h : Law P) : IsProbabilityMeasure P :=
  (h.process.hasLaw_eval 0).isProbabilityMeasure

public lemma Law.unique (h : Law P) (h' : Law Q) : P = Q := by
  let forget (ω : Axis) : ℝ≥0 → ℝ := ω
  have m : Measurable forget :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have proj {P} (h : Law P) : IsProjectiveLimit (P.map forget) projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict m]
    exact (h.process.hasLaw I).map_eq
  refine dense_embed.map_injective ?_
  let eval (f : ℝ≥0 → ℝ) (n : ℕ) := f (denseSeq _ n)
  have e : Measurable eval := Measurable.of_eval fun _ => measurable_pi_apply _
  change P.map (eval ∘ forget) = Q.map (eval ∘ forget)
  rw [← Measure.map_map e m, ← Measure.map_map e m, (proj h).unique (proj h')]

public theorem exists_law : ∃! P, Law P := by
  classical
  obtain ⟨P, h⟩ := exists_raw
  let r := raw (fun t (ω : ℝ≥0 → ℝ) => ω t)
  let path (ω : ℝ≥0 → ℝ) : Axis := if c : Continuous (r ω) then ⟨r ω, c⟩ else 0
  have agrees (t : ℝ≥0) : ∀ᵐ ω ∂P, ω t = path ω t := by
    filter_upwards [regular h, version h t] with ω c he
    unfold path
    rw [dite_eq_left (show Continuous (r ω) from c)]
    exact he.symm
  have am : AEMeasurable path P :=
    dense_embed.aemeasurable_comp_iff.mp (AEMeasurable.of_eval fun n =>
      (h.aemeasurable _).congr (agrees _))
  suffices goal : Law (P.map path) from ⟨_, goal, fun _ hp => Law.unique hp goal⟩
  have hp : IsPreBrownianReal (fun t ω => path ω t) P := h.congr agrees
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ (fun ω => ω.continuous)⟩
  have m : Measurable (fun ω : Axis => I.restrict (π := fun _ => ℝ) ω) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  refine ⟨m.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable m.aemeasurable am]
  exact (hp.hasLaw I).map_eq

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Wiener
