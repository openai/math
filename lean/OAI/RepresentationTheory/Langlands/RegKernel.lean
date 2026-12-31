module

public import OAI.NumberTheory.Langlands.HilbRep.Subrep
public import OAI.RepresentationTheory.Langlands.Reg
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact kernels on the regular representation
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.reg

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open scoped Pointwise ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MulAction G X] [ContinuousSMul G X]
  (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
  [MeasurableSpace G] [BorelSpace G]

/-- A homogeneous space where L² functions pull back to locally integrable functions. -/
structure Local (p : G → X) (dg : Measure G) : Prop where
  quotient : IsQuotientMap p
  equiv : ∀ g h, p (g*h) = h⁻¹ • p g
  bound : ∀ {s : Set G}, IsCompact s →
    ∃ C : ℝ, 0 < C ∧ ∀ (v : reg G μ) (F : X → ℂ), Measurable F → lp v =ᵐ[μ] F →
      IntegrableOn (fun g => ‖F (p g)‖) s dg ∧
      ∫ g in s, ‖F (p g)‖ ∂dg ≤ C * ‖v‖

variable {μ} {p : G → X} {dg : Measure G}

lemma Local.of_bound (hp : IsQuotientMap p) (he : ∀ g h, p (g*h) = h⁻¹ • p g)
    (hb : ∀ {s : Set G}, IsCompact s →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : X → ℝ≥0∞), Measurable F →
        ∫⁻ g in s, F (p g) ∂dg ≤ C * ∫⁻ x, F x ∂μ) :
    Local μ p dg := by
  refine ⟨hp, he, fun {s} hs => ?_⟩
  obtain ⟨C, hC, hb⟩ := hb hs
  let V := (μ Set.univ ^ (2⁻¹ : ℝ)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C.toReal * V + 1, by positivity, fun v F hF hv => ?_⟩
  have hM : AEStronglyMeasurable (fun g => F (p g)) (dg.restrict s) :=
    (hF.comp hp.continuous.measurable).aestronglyMeasurable
  have h := hb _ hF.enorm
  have hv' : (fun x => ‖lp v x‖ₑ) =ᵐ[μ] fun x => ‖F x‖ₑ := hv.mono fun _ => congrArg _
  rw [← lintegral_congr_ae hv'] at h
  have ht := ENNReal.mul_lt_top hC.lt_top
    ((Lp.memLp (lp v)).integrable (by norm_num)).2
  have hi : Integrable (fun g => F (p g)) (dg.restrict s) :=
    ⟨hM, lt_of_le_of_lt h ht⟩
  refine ⟨hi.norm, ?_⟩
  calc
    _ ≤ C.toReal * ∫ x, ‖lp v x‖ ∂μ := by
      rw [integral_norm_eq_lintegral_enorm hM,
          integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
          ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono ht.ne h
    _ ≤ C.toReal * (‖v‖ * V) :=
      mul_le_mul_of_nonneg_left (integral_norm_L2_le _) ENNReal.toReal_nonneg
    _ = C.toReal * V * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [dg.IsMulLeftInvariant] [IsLocallyFiniteMeasure dg]

lemma realizes_kernel (hp : Local μ p dg) {s : Set G} (hs : IsCompact s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : G → ℂ) (B : ℝ), Continuous k → Function.support k ⊆ s →
      (∀ g, ‖k g‖ ≤ B) → ∀ v : reg G μ,
        ∃ f, Realizes p (∫ g, k g • (reg G μ).ρ g v ∂dg) f ∧ ‖f 1‖ ≤ C * B * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := hp.bound hs
  refine ⟨C, hC, fun k B hk hks hb v => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 1)
  let F x := ∫ g, k g * lp v (g⁻¹ • x) ∂dg
  have hF (x) : F (p x) = ∫ g, k (x⁻¹ * g) * lp v (p g) ∂dg := by
    rw [← integral_mul_left_eq_self _ x]
    simp only [inv_mul_cancel_left, hp.equiv]; rfl
  have hm := (Lp.stronglyMeasurable (lp v)).measurable
  have hi := hk.integrable_of_hasCompactSupport (μ := dg)
    (HasCompactSupport.of_support_subset_isCompact hs hks)
  refine ⟨F ∘ p, ⟨F, hp.quotient.continuous_iff.mpr ?_,
    ae_conv hi measurable_id hm EventuallyEq.rfl, rfl⟩, ?_⟩
  · rw [Function.comp_def]
    simp_rw [hF]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨U, hU, hUx⟩ := exists_compact_mem_nhds x
    obtain ⟨_, -, hu⟩ := hp.bound (hU.mul hs)
    have hv := (hu v _ hm EventuallyEq.rfl).1
    refine continuousAt_of_dominated (Eventually.of_forall fun _ =>
      ((hk.measurable.comp (measurable_const.mul measurable_id')).mul
        (hm.comp hp.quotient.continuous.measurable)).aestronglyMeasurable) ?_
      ((integrable_indicator_iff (hU.mul hs).measurableSet).mpr (hv.const_mul B))
      (Eventually.of_forall fun _ =>
        ((hk.comp (continuous_id'.inv.mul continuous_const)).mul continuous_const).continuousAt)
    filter_upwards [hUx] with y hy
    refine Eventually.of_forall fun g => ?_
    rw [norm_mul]
    by_cases hg : g ∈ U * s
    · rw [Set.indicator_of_mem hg]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
    have hz : k (y⁻¹ * g) = 0 := by
      by_contra he
      exact hg ⟨_, hy, _, hks he, mul_inv_cancel_left _ _⟩
    rw [Set.indicator_of_notMem hg, hz, norm_zero, zero_mul]
  · obtain ⟨hi', hb'⟩ := h v _ hm EventuallyEq.rfl
    simp only [Function.comp_apply, hF, inv_one, one_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)]
    · calc
        _ ≤ ∫ g in s, B * ‖lp v (p g)‖ ∂dg :=
          norm_integral_le_of_norm_le (hi'.const_mul B) (Eventually.of_forall fun g => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
        _ ≤ B * (C * ‖v‖) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hb' hB
        _ = _ := by ring
    · intro g hg
      have hz : k g = 0 := by by_contra he; exact hg (hks he)
      rw [hz, zero_mul]

/-! ## Periods on L²: stability of a.e. vanishing -/

variable {α : Type*} [MeasurableSpace α]
  (hp : Local μ p dg)
  (ν : Measure α) [IsFiniteMeasure ν]
  {b : α → G} (hb : Measurable b)
  (hc : ∃ t, IsCompact t ∧ ∀ a, ∃ y ∈ t, p (b a) = p y)
  {v : reg G μ} {f : G → ℂ}

include hp hb hc

omit [T2Space G] [dg.IsMulLeftInvariant] [IsLocallyFiniteMeasure dg] in
lemma period_continuous (hf : Realizes p v f) :
    Continuous (fun g => ∫ a, f (b a * g) ∂ν) ∧
    ∀ g, Integrable (fun a => f (b a * g)) ν := by
  obtain ⟨t, ht, ht'⟩ := hc
  obtain ⟨F, hF, -, rfl⟩ := hf
  have h := hF.comp hp.quotient.continuous
  have hbnd (x) : ∃ C : ℝ, ∀ᶠ g in 𝓝 x, ∀ a, ‖(F ∘ p) (b a * g)‖ ≤ C := by
    obtain ⟨s, hs, hsx⟩ := exists_compact_mem_nhds x
    obtain ⟨C, hC⟩ := (ht.mul hs).exists_bound_of_continuousOn h.continuousOn
    refine ⟨C, ?_⟩
    filter_upwards [hsx] with g hg
    intro a
    obtain ⟨y, hy, he⟩ := ht' a
    rw [Function.comp_apply, hp.equiv, he, ← hp.equiv]
    exact hC _ (Set.mul_mem_mul hy hg)
  have hm (g) : AEStronglyMeasurable (fun a => (F ∘ p) (b a * g)) ν :=
    (h.measurable.comp (hb.mul_const g)).aestronglyMeasurable
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨C, hC⟩ := hbnd x
    exact continuousAt_of_dominated (Eventually.of_forall hm)
      (hC.mono fun _ => Eventually.of_forall) (integrable_const C)
      (Eventually.of_forall fun _ =>
        (h.comp (continuous_const.mul continuous_id')).continuousAt)
  · intro g
    obtain ⟨C, hC⟩ := hbnd g
    exact (integrable_const C).mono' (hm g) (Eventually.of_forall hC.self_of_nhds)

omit hp hb hc in
def period (p : G → X) (ν : Measure α) (b : α → G) (F : X → ℂ) (g : G) :=
  ∫ a, F (p (b a * g)) ∂ν

omit [T2Space G] [LocallyCompactSpace G] in
lemma period_bound {s : Set G} (hs : IsCompact s) :
    ∃ C : ℝ, ∀ {v : reg G μ} {F : X → ℂ}, Measurable F → lp v =ᵐ[μ] F →
      (∀ᵐ g ∂dg.restrict s, Integrable (fun a => F (p (b a * g))) ν) ∧
      IntegrableOn (period p ν b F) s dg ∧
      ∫ g in s, ‖period p ν b F g‖ ∂dg ≤ C * ‖v‖ := by
  obtain ⟨t, ht, ht'⟩ := hc
  obtain ⟨C, -, hC⟩ := hp.bound (ht.mul hs)
  refine ⟨ν.real Set.univ * C, ?_⟩
  intro v F hF he'
  obtain ⟨hi, hle⟩ := hC v F hF he'
  have hm := hF.comp hp.quotient.continuous.measurable
  have hbd (a) : IntegrableOn (fun g => F (p (b a * g))) s dg ∧
      ∫ g in s, ‖F (p (b a * g))‖ ∂dg ≤ C * ‖v‖ := by
    obtain ⟨y, hy, he⟩ := ht' a
    have heq g : p (b a * g) = p (y * g) := by rw [hp.equiv, hp.equiv, he]
    have hemp := measurePreserving_mul_left dg y
    have emb : MeasurableEmbedding (y * ·) := (Homeomorph.mulLeft y).measurableEmbedding
    simp_rw [heq]
    constructor
    · have hf : IntegrableOn (F ∘ p) (t * s) dg :=
        (integrable_norm_iff hm.aestronglyMeasurable).mp hi
      exact ((hemp.integrableOn_comp_preimage emb).mpr hf).mono_set (fun g hg => Set.mul_mem_mul hy hg)
    · rw [← hemp.setIntegral_image_emb emb (fun g => ‖F (p g)‖) s]
      refine le_trans (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall ?_)) hle
      rintro _ ⟨g, hg, rfl⟩
      exact Set.mul_mem_mul hy hg
  have hi : Integrable (fun z => F (p (b z.1 * z.2))) (ν.prod (dg.restrict s)) := by
    have hm' := hm.comp ((hb.comp measurable_fst).mul measurable_snd)
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun a => (hbd a).1,
       (integrable_const (C * ‖v‖)).mono' hm'.norm.aestronglyMeasurable.integral_prod_right'
        (Eventually.of_forall fun a => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hbd a).2
  refine ⟨hi.prod_left_ae, hi.integral_prod_right, ?_⟩
  refine le_trans (integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
    fun _ => norm_integral_le_integral_norm _) ?_
  rw [← integral_integral_swap hi.norm]
  refine (integral_mono hi.norm.integral_prod_left (integrable_const _)
    fun a => (hbd a).2).trans ?_
  rw [integral_const, smul_eq_mul, mul_assoc]

omit hp hb hc [dg.IsMulLeftInvariant] [IsLocallyFiniteMeasure dg] in
lemma ae_compact {P : G → Prop}
    (h : ∀ s, IsCompact s → ∀ᵐ g ∂dg.restrict s, P g) :
    ∀ᵐ g ∂dg, P g := by
  let S := CompactExhaustion.choice G
  have ht : ∀ᵐ g ∂dg, ∀ i, g ∈ S i → P g :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' (S.isCompact i).measurableSet).mp (h _ (S.isCompact _))
  filter_upwards [ht] with g hg
  obtain ⟨i, hi⟩ := S.exists_mem g
  exact hg i hi

variable {F : X → ℂ}

lemma period_integrable (hF : Measurable F) (he : lp v =ᵐ[μ] F) :
    ∀ᵐ g ∂dg, Integrable (fun a => F (p (b a * g))) ν :=
  ae_compact fun _ hs => ((period_bound hp ν hb hc hs).choose_spec hF he).1

omit hp hb hc in
def vanishing (p : G → X) (dg : Measure G) (ν : Measure α) (b : α → G) :
    Set (reg G μ) :=
  {v | ∃ F : X → ℂ, Measurable F ∧ lp v =ᵐ[μ] F ∧ period p ν b F =ᵐ[dg] 0}

lemma period_zero (hv : v ∈ closure (vanishing p dg ν b))
    (hF : Measurable F) (he : lp v =ᵐ[μ] F) :
    period p ν b F =ᵐ[dg] 0 := by
  refine ae_compact fun s hs => ?_
  obtain ⟨C, hC⟩ := period_bound hp ν hb hc hs
  obtain ⟨ha, hi, -⟩ := hC hF he
  have ht : ∫ g in s, ‖period p ν b F g‖ ∂dg ≤ C * ‖v - v‖ := by
    refine closure_minimal (t := {w | _ ≤ C * ‖v - w‖}) ?_ (isClosed_le continuous_const
      (continuous_const.mul (continuous_const.sub continuous_id').norm)) hv
    rintro w ⟨H, hH, he', hz⟩
    have hs : lp (v-w) =ᵐ[μ] F-H := (Lp.coeFn_sub _ _).trans (he.sub he')
    refine le_of_eq_of_le (integral_congr_ae ?_) (hC (hF.sub hH) hs).2.2
    filter_upwards [ha, (hC hH he').1, ae_restrict_of_ae hz] with g hf hk hk'
    simp only [period, Pi.sub_apply, Pi.zero_apply] at hk' ⊢
    rw [integral_sub hf hk, hk', sub_zero]
  rw [sub_self, norm_zero, mul_zero] at ht
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi.norm).mp
    (le_antisymm ht (integral_nonneg fun _ => norm_nonneg _))] with g hg
  exact norm_eq_zero.mp hg

lemma vanishing_iff (hF : Measurable F) (he : lp v =ᵐ[μ] F) :
    v ∈ vanishing p dg ν b ↔ period p ν b F =ᵐ[dg] 0 :=
  ⟨fun hv => period_zero hp ν hb hc (subset_closure hv) hF he, fun h => ⟨F, hF, he, h⟩⟩

lemma vanishing_iff_pointwise [dg.IsOpenPosMeasure] (hf : Realizes p v f) :
    v ∈ vanishing p dg ν b ↔ ∀ g, ∫ a, f (b a * g) ∂ν = 0 := by
  have hf' := (period_continuous hp ν hb hc hf).1
  obtain ⟨F, hF, he, rfl⟩ := hf
  rw [vanishing_iff hp ν hb hc hF.measurable he]
  exact (hf'.ae_eq_iff_eq dg continuous_const).trans funext_iff

lemma vanishing_subrep :
    ∃ S : HilbRep.Subrep (reg G μ), ∀ v, v ∈ S.S ↔ v ∈ vanishing p dg ν b := by
  let S : Submodule ℂ (reg G μ) :=
    { carrier := vanishing p dg ν b
      zero_mem' := ⟨0, measurable_const, Lp.coeFn_zero ..,
        Eventually.of_forall fun _ => integral_zero ..⟩
      add_mem' := by
        rintro v w ⟨F, hF, ev, hv⟩ ⟨H, hH, ew, hw⟩
        refine ⟨F+H, hF.add hH, (Lp.coeFn_add _ _).trans (ev.add ew), ?_⟩
        filter_upwards [hv, hw, period_integrable hp ν hb hc hF ev, period_integrable hp ν hb hc hH ew]
          with _ hv hw hi hj
        simp only [period, Pi.add_apply, Pi.zero_apply] at hv hw ⊢
        rw [integral_add hi hj, hv, hw, add_zero]
      smul_mem' := by
        rintro c v ⟨F, hF, ev, hv⟩
        refine ⟨c • F, measurable_const.smul hF, (Lp.coeFn_smul _ _).trans ?_, ?_⟩
        · filter_upwards [ev] with _ h using congrArg (c • ·) h
        · filter_upwards [hv] with _ h
          simp only [period, Pi.smul_apply, Pi.zero_apply] at h ⊢
          rw [integral_smul, h, smul_zero] }
  refine ⟨⟨S, isClosed_of_closure_subset ?_, ?_⟩, fun _ => Iff.rfl⟩
  · intro v hv
    have hm := (Lp.stronglyMeasurable (lp v)).measurable
    exact ⟨_, hm, .rfl, period_zero hp ν hb hc hv hm .rfl⟩
  · rintro g v ⟨F, hF, ev, hv⟩
    refine ⟨(fun x => F (g⁻¹ • x)), hF.comp (measurable_const.smul measurable_id'),
      (coe_ρ v g).trans ((measurePreserving_smul ..).quasiMeasurePreserving.ae ev), ?_⟩
    filter_upwards [(quasiMeasurePreserving_mul_right dg g).ae hv] with h hh
    simpa only [period, ← hp.equiv, mul_assoc, Pi.zero_apply] using hh

end OAI.RepresentationTheory.Langlands.reg
