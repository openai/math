module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ModelConvergence
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import OAI.NumberTheory.Transcendence.VolumeComparison.Probability

/-!
## The simultaneous scopes

We realize every high-probability condition, not just the
particular cost tests, by a high-probability filter.
Also the singleton window and distribution-at-fixed-embedding reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

open ProbabilityTheory VolumeComparison

private theorem pick {ι : Type} (f : Filter ι) [NeBot f]
    {X : ι → Type*} [∀ i, Small.{0} (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (good : ∀ i, X i → Prop) (hg : ∀ i, ∀ᵐ x ∂μ i, good i x) :
    ∃ (J : Type) (U : Ultrafilter J) (k : J → ι) (x : ∀ j, X (k j)),
      Tendsto k U f ∧ (∀ j, good (k j) (x j)) ∧
      ∀ p : ∀ i, X i → Prop,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, HP (μ i) ε (p i)) →
        ∀ᶠ j in U, p (k j) (x j) := by
  let e := equivShrink.{0} ((i : ι) × {x // good i x})
  let freq : Filter (Shrink.{0} ((i : ι) × {x // good i x})) := {
    sets := {s | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f,
      HP (μ i) ε (fun x => ∀ h, e ⟨i,x,h⟩ ∈ s)}
    univ_sets := fun _ h => .of_forall fun _ => .of_forall (fun _ _ => trivial) h.le
    sets_of_superset := fun hs sub ε h =>
      (hs ε h).mono fun _ h => h.mono fun _ a g => sub (a g)
    inter_sets := fun hs ht ε h =>
      ((hs _ (half_pos h)).and (ht _ (half_pos h))).mono fun _ e =>
        ((e.1.and e.2).weaken (add_halves _).le).mono fun _ a g => ⟨a.1 g,a.2 g⟩
  }
  have : NeBot freq := by
    rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
    intro h
    obtain ⟨i,r⟩ := (h (1/2) (by norm_num)).exists
    obtain ⟨x,o,g⟩ := (r.and_ae (hg i)).exists (by norm_num)
    exact o g
  refine ⟨_, Ultrafilter.of freq, fun j => (e.symm j).1, fun j => (e.symm j).2.1, ?_,
    fun j => (e.symm j).2.2, ?_⟩
  · intro s hs
    apply Ultrafilter.of_le
    intro ε h
    filter_upwards [hs] with i hi
    exact .of_forall (fun _ _ => by simpa) h.le
  · intro p hp
    apply Ultrafilter.of_le
    intro ε h
    refine (hp ε h).mono fun i hi => hi.mono fun x a g => ?_
    dsimp
    rw [e.symm_apply_apply]
    exact a

variable (D : Roof K S)

private lemma cylinder (e : EvaluationWindow K) (t : PositiveTemperature) :
    marg D t (Prod.fst ⁻¹' e.window) = sky K none e.window :=
  ((D.sheet _ t.2).joint_fst _ (has_arch D)).measure_preimage e.measurable.nullMeasurableSet

lemma marg_prob (t : PositiveTemperature) : IsProbabilityMeasure (marg D t) := by
  exact (show ∀ v hv, IsProbabilityMeasure ((D.sheet _ t.2).joint v hv) from
    fun _ _ => inferInstance) _ (has_arch D)

attribute [local instance] marg_prob sight_sky

lemma watch_full (t) : watch D (EvaluationWindow.full K) t = marg D t := by
  simp [watch,EvaluationWindow.full]

lemma watch_prob (e t) : IsProbabilityMeasure (watch D e t) := by
  rw [watch]
  exact cond_isProbabilityMeasure (by rw [cylinder]; exact e.pos)

attribute [local instance] watch_prob

lemma marg_valid (t) : ∀ᵐ z ∂marg D t, valid D t z :=
  (D.sheet _ t.2).ae_support _ (has_arch D)

lemma watch_valid (e t) : ∀ᵐ z ∂watch D e t, valid D t z :=
  cond_absolutelyContinuous.ae_le (marg_valid D t)

lemma watch_inside (e t) : ∀ᵐ z ∂watch D e t, z.1 ∈ e.window := by
  rw [watch,ae_iff,cond_apply (measurable_fst e.measurable)]
  change _ * marg D t (_ ∩ (Prod.fst ⁻¹' e.window)ᶜ) = 0
  rw [Set.inter_compl_self,measure_empty,mul_zero]

lemma exists_scope (e : EvaluationWindow K) : Nonempty (Scope D e) := by
  let f := comap (Subtype.val : PositiveTemperature → ℝ) (𝓝 0)
  have : NeBot f := by
    refine comap_neBot_iff.mpr fun s hs => ?_
    obtain ⟨x,hx,h⟩ := @Filter.nonempty_of_mem _ (𝓝[>] (0 : ℝ)) _ _
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hs))
    exact ⟨⟨x,hx⟩,h⟩
  obtain ⟨J,U,k,x,hk,hg,hx⟩ := pick f (watch D e)
    (fun t z => z.1 ∈ e.window ∧ valid D t z) fun _ =>
      (watch_inside ..).and (watch_valid ..)
  refine ⟨⟨J, U, k, x, tendsto_comap_iff.mp hk, fun i => (hg i).1, fun i => (hg i).2,
    fun p hp => hx p fun ε h => ?_⟩⟩
  unfold Likely at hp
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hp _ (ENNReal.ofReal_pos.mpr h)] with _ hp
  exact (HP.enn_iff h.le).mpr hp

lemma likely_all (e : EvaluationWindow K) {ι : Type} [Finite ι] (p : ι → ∀ t, EmbeddingPrice K t → Prop)
    (hp : ∀ i, Likely D e (p i)) : Likely D e (fun t z => ∀ i, p i t z) := by
  let := Fintype.ofFinite ι
  unfold Likely at *
  have h := tendsto_finsetSum Finset.univ (fun i _ => hp i)
  rw [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun t => ?_)
  · simp only [not_forall, Set.ofPred_exists]
    simpa only [tsum_fintype] using
      measure_iUnion_le (μ := watch D e t) (fun i => {z | ¬ p i t z})

private lemma cond_point {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A B) [IsMarkovKernel κ] (σ : A) (h : μ {σ} ≠ 0) :
    (μ ⊗ₘ κ)[| Prod.fst ⁻¹' {σ}] = (κ σ).map (Prod.mk σ) := by
  ext s hs
  rw [cond_apply (measurable_fst (measurableSet_singleton _)), Measure.map_apply
    measurable_prodMk_left hs,
    show Prod.fst ⁻¹' {σ} ∩ s = {σ} ×ˢ (Prod.mk σ ⁻¹' s) by ext ⟨a,b⟩; simp +contextual,
    show (Prod.fst ⁻¹' {σ} : Set (A × B)) = {σ} ×ˢ Set.univ by ext; simp,
    Measure.compProd_apply_prod (measurableSet_singleton _) MeasurableSet.univ,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurable_prodMk_left hs),
    lintegral_singleton, lintegral_singleton, measure_univ, one_mul, mul_comm _ (μ {σ}),
    ENNReal.inv_mul_cancel_left h (measure_ne_top _ _)]

lemma vista_singleton {K : Type} [Field K] [NumberField K] {S : Set RPlace}
    (D : Roof K S) (σ : ArchEmbedding K) :
    ∃ e : EvaluationWindow K, e.window = {σ} ∧ ∀ t,
      watch D e t = (((D.sheet _ t.2).law none (has_arch D)) σ).map (Prod.mk σ) := by
  have : MeasurableSingletonClass (ArchEmbedding K) :=
    (show ∀ v, MeasurableSingletonClass (K →+* completedAt v) from fun _ => inferInstance) _
  have h : sky K none {σ} ≠ 0 := by rw [sky_singleton]; simp
  refine ⟨⟨_,measurableSet_singleton _,h⟩,rfl, fun t => ?_⟩
  let := (D.sheet _ t.2).markov none (has_arch D)
  exact cond_point _ ((D.sheet _ t.2).law none (has_arch D)) σ h

variable {D}

lemma track (target : ℝ) (f : ∀ t, EmbeddingPrice K t → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hm : ∀ t, Measurable (f t))
    (hi : ∀ t, Integrable (f t) (marg D t))
    (hu : ∀ t z, valid D t z → f t z ≤ target + t.val * C)
    (hl : ∀ t : PositiveTemperature, target - t.val * C ≤ ∫ z, f t z ∂(marg D t)) :
    Tracks D target f C := by
  let g (t : PositiveTemperature) z := target + t.val * C - f t z
  have hw (e t) : Integrable (f t) (watch D e t) := by
    apply (hi t).restrict.smul_measure
    rw [cylinder]
    exact ENNReal.inv_ne_top.mpr e.pos
  have hb (e : EvaluationWindow K) (t : PositiveTemperature) :
      ∫ z, g t z ∂(watch D e t) ≤ t.val * (2 * C / e.mass) := by
    rw [watch,ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      cylinder, ENNReal.toReal_inv]
    rw [← mul_div_assoc, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg_of_nonneg ENNReal.toReal_nonneg)
    refine (setIntegral_le_integral ((integrable_const _).sub (hi t)) ?_).trans ?_
    · exact (marg_valid ..).mono fun z hz => sub_nonneg.mpr (hu _ z hz)
    · simp only [Pi.sub_apply]
      rw [integral_sub (integrable_const _) (hi t), integral_const, probReal_univ, one_smul]
      linarith only [hl t]
  have hp (e : EvaluationWindow K) (ε : ℝ) (h : 0 < ε) :
      Likely D e (fun t z => |f t z - target| < ε) := by
    have lim : Tendsto (Subtype.val : PositiveTemperature → ℝ) (comap Subtype.val (𝓝 0)) (𝓝 0) :=
      tendsto_comap
    have lim' : Tendsto (fun t : PositiveTemperature => ENNReal.ofReal (t.val * (2 * C / e.mass) / ε))
        (comap Subtype.val (𝓝 0)) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((lim.mul_const (2 * C / e.mass)).div_const ε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim'
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [(lim.mul_const C).eventually
      (gt_mem_nhds (by simpa only [zero_mul] using h))] with t (ht : t.val * C < ε)
    have good := watch_valid D e t
    have hmark := HP.markov (f := g t) (good.mono fun z hz => sub_nonneg.mpr (hu _ z hz))
      ((integrable_const _).sub (hw e t)) h (hb e t)
    refine HP.enn_bound (hmark.mono_ae (good.mono ?_))
    intro z hz hz'
    apply abs_lt.mpr
    unfold g at hz'
    constructor
    · linarith only [hz',mul_nonneg t.2.le hc]
    · linarith only [hu _ z hz,ht]
  refine ⟨hc,hm,hw,hu,hl,fun e t => ?_,hp,fun {e} d => ?_⟩
  · specialize hb e t
    unfold g at hb
    rw [integral_sub (integrable_const _) (hw e t), integral_const,
      probReal_univ, one_smul] at hb
    linarith only [hb,mul_nonneg t.2.le hc]
  · exact Metric.tendsto_nhds.mpr fun ε h =>
      (d.retains _ (hp e ε h)).mono fun i a => by rwa [Real.dist_eq]

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
