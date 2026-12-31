module

public import OAI.MeasureTheory.Langlands.MeasureLaw
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Conditional prediction under contraction of context

A measure preserving transformation fixing the target and pulling extra information
back into our conditioning σ-field shows this extra information does not change
the prediction; hence conditionally independent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum

open MeasureTheory.Langlands

variable {Ω Z Y V : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {c : Ω → Z} {y : Ω → Y} {v : Ω → V} {S : Set Y}

private lemma ae_eq_correlation {p q : Ω → ℝ≥0∞}
    (mp : Measurable p) (mq : Measurable q)
    (hp : ∀ ω, p ω ≤ 1) (hq : ∀ ω, q ω ≤ 1)
    (eq : ∫⁻ ω, q ω * q ω ∂μ = ∫⁻ ω, p ω * p ω ∂μ)
    (epq : ∫⁻ ω, q ω * p ω ∂μ = ∫⁻ ω, p ω * p ω ∂μ) : q =ᵐ[μ] p := by
  have amgm (ω : Ω) :
      let a := q ω * p ω + q ω * p ω
      let b := q ω * q ω + p ω * p ω
      a ≤ b ∧ (a = b → q ω = p ω) := by
    dsimp only
    have p' := (hp ω).trans_lt ENNReal.one_lt_top
    have q' := (hq ω).trans_lt ENNReal.one_lt_top
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ← ENNReal.toReal_eq_toReal_iff' q'.ne p'.ne,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul]
    constructor
    · nlinarith [sq_nonneg ((q ω).toReal - (p ω).toReal)]
    · intro h
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith
  have ae' : (fun ω ↦ q ω * p ω + q ω * p ω) =ᵐ[μ]
      (fun ω ↦ q ω * q ω + p ω * p ω) := by
    refine ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun ω ↦ (amgm ω).1)
      ?_ (((mq.mul mq).add (mp.mul mp)).aemeasurable) ?_
    · refine (lt_of_le_of_lt (b := ∫⁻ _ω : Ω, (1 * 1 + 1 * 1 : ℝ≥0∞) ∂μ)
        (lintegral_mono fun ω ↦ add_le_add
          (mul_le_mul' (hq ω) (hp ω)) (mul_le_mul' (hq ω) (hp ω))) ?_).ne
      simp only [lintegral_const]
      finiteness
    · rw [lintegral_add_left (f := fun x ↦ q x * q x) (mq.mul mq),
        lintegral_add_left (f := fun x ↦ q x * p x) (mq.mul mp), eq, epq]
  exact ae'.mono fun ω ↦ (amgm ω).2

lemma cond_weight (mc : Measurable c) (my : Measurable y)
    (hS : MeasurableSet S) {g : Z → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ z, g z * condDistrib y c μ z S ∂μ.map c =
      ∫⁻ ω in y ⁻¹' S, g (c ω) ∂μ := by
  let f (a : Z × Y) := S.indicator (fun _ ↦ g a.1) a.2
  have mf : Measurable f := by
    classical
    exact (mg.comp measurable_fst).ite (measurable_snd hS) measurable_const
  have eq := Measure.lintegral_compProd (μ := μ.map c) (κ := condDistrib y c μ) mf
  rw [compProd_map_condDistrib mc.aemeasurable my.aemeasurable, lintegral_map mf (mc.prodMk my)] at eq
  simp only [f, lintegral_indicator hS, setLIntegral_const] at eq
  rw [← eq, ← lintegral_indicator (my hS)]
  apply lintegral_congr
  intro ω
  by_cases h : y ω ∈ S <;> simp [h]

lemma cond_weight' (mc : Measurable c) (my : Measurable y)
    (hS : MeasurableSet S) {g : Ω → ℝ≥0∞} (mg : Measurable[mZ.comap c] g) :
    ∫⁻ ω, g ω * condDistrib y c μ (c ω) S ∂μ =
      ∫⁻ ω in y ⁻¹' S, g ω ∂μ := by
  obtain ⟨g', mg', rfl⟩ := mg.exists_eq_measurable_comp
  exact (lintegral_map (mg'.mul ((condDistrib y c μ).measurable_coe hS)) mc).symm.trans
    (cond_weight mc my hS mg')

structure Contract (μ : Measure Ω) (c : Ω → Z) (y : Ω → Y) (T : Ω → Ω) : Prop where
  mp : MeasurePreserving T μ μ
  fix : y ∘ T = y
  contract : Measurable[mZ.comap c] (c ∘ T)

omit mΩ in
lemma see (c : Ω → Z) : Measurable[mZ.comap c] c := fun s hs ↦ ⟨s, hs, rfl⟩

variable {T : Ω → Ω}

lemma Contract.predict (hT : Contract μ c y T)
    (mc : Measurable c) (my : Measurable y) (hS : MeasurableSet S)
    {B : Set Ω} (hB : MeasurableSet B) (ht : MeasurableSet[mZ.comap c] (T ⁻¹' B)) :
    ∫⁻ ω in B, condDistrib y c μ (c ω) S ∂μ = μ (B ∩ y ⁻¹' S) := by
  let p (ω : Ω) := condDistrib y c μ (c ω) S
  have mp : Measurable p := ((condDistrib y c μ).measurable_coe hS).comp mc
  have hp : ∀ ω, p ω ≤ 1 := fun _ ↦ prob_le_one
  have inv : (fun ω ↦ p (T ω)) =ᵐ[μ] p := by
    refine ae_eq_correlation mp (mp.comp hT.mp.measurable) hp (fun _ ↦ hp _)
      (hT.mp.lintegral_comp (mp.mul mp)) ?_
    have m := (condDistrib y c μ).measurable_coe hS
    refine (cond_weight' mc my hS (m.comp hT.contract)).trans ?_
    refine Eq.trans ?_ (cond_weight' mc my hS (m.comp (see c))).symm
    simpa only [Function.comp_apply, p, ← preimage_comp, hT.fix] using hT.mp.setLIntegral_comp_preimage (my hS) mp
  refine (hT.mp.setLIntegral_comp_preimage hB mp).symm.trans ?_
  refine (lintegral_congr_ae (ae_restrict_of_ae inv)).trans ?_
  refine (setLIntegral_condDistrib_of_measurableSet mc my.aemeasurable hS ht).trans ?_
  simpa only [preimage_inter, ← preimage_comp, hT.fix] using
    hT.mp.measure_preimage (hB.inter (my hS)).nullMeasurableSet

lemma Contract.joint (hT : Contract μ c y T)
    (mc : Measurable c) (my : Measurable y) (mv : Measurable v)
    (ht : Measurable[mZ.comap c] (v ∘ T)) :
    condDistrib (fun ω ↦ (y ω, v ω)) c μ =ᵐ[μ.map c]
      ⇑(condDistrib y c μ ×ₖ condDistrib v c μ) := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mc (my.prodMk mv) ?_
  rw [Measure.ext_prod₃_iff]
  intro s t u hs ht' hu
  rw [Measure.map_apply (mc.prodMk (my.prodMk mv)) (hs.prod (ht'.prod hu)),
    mk_preimage_prod, mk_preimage_prod, Measure.compProd_apply_prod hs (ht'.prod hu)]
  simp only [Kernel.prod_apply, Measure.prod_prod]
  rw [inter_comm (y ⁻¹' t), ← inter_assoc, ← hT.predict mc my ht' ((mc hs).inter (mv hu))
    ((hT.contract hs).inter (ht hu))]
  rw [← Measure.restrict_restrict (mc hs), ← lintegral_indicator (mc hs),
    ← lintegral_indicator hs]
  refine Eq.trans ?_ ((cond_weight (μ := μ) mc mv hu
    (((condDistrib y c μ).measurable_coe ht').indicator hs)).symm.trans ?_)
  · exact lintegral_congr fun ω ↦ rfl
  · apply lintegral_congr
    intro z
    by_cases hz : z ∈ s <;> simp [hz]

/-- The release's conditional distribution uses the zero measure when the joint map
is not almost everywhere measurable. -/
def condDistribOrZero (y : Ω → Y) (c : Ω → Z) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Kernel Z Y :=
  (mapOrZero (fun ω ↦ (c ω, y ω)) μ).condKernel

lemma condDistribOrZero_eq (mc : AEMeasurable c μ) (my : AEMeasurable y μ) :
    condDistribOrZero y c μ = condDistrib y c μ := by
  simp only [condDistribOrZero, mapOrZero_eq_map (mc.prodMk my), condDistrib]

lemma condDistrib_eq {c' : Ω → Z} {y' : Ω → Y}
    (e : mapOrZero (fun ω ↦ (c ω, y ω)) μ = mapOrZero (fun ω ↦ (c' ω, y' ω)) μ) :
    condDistribOrZero y c μ = condDistribOrZero y' c' μ := by
  simp [condDistribOrZero, e]

lemma condDistrib_eq_of_map {c' : Ω → Z} {y' : Ω → Y}
    (e : μ.map (fun ω ↦ (c ω, y ω)) = μ.map (fun ω ↦ (c' ω, y' ω))) :
    condDistrib y c μ = condDistrib y' c' μ := by
  simp [condDistrib, e]

variable [StandardBorelSpace Ω] [Nonempty Ω]

lemma given_map_of_aemeasurable (mc : AEMeasurable c μ) (my : Measurable y) : ∀ᵐ z ∂μ.map c,
    (condDistrib id c μ z).map y = condDistrib y c μ z := by
  filter_upwards [condDistrib_comp mc measurable_id.aemeasurable my] with z hz
  simpa only [Function.comp_id, Kernel.map_apply _ my] using hz.symm

/-- Without measurability of `c`, use the release's pushforward convention.
If `c` is not a.e. measurable the almost-everywhere conclusion is vacuous. -/
lemma given_map (my : Measurable y) : ∀ᵐ z ∂mapOrZero c μ,
    (condDistribOrZero id c μ z).map y = condDistribOrZero y c μ z := by
  apply ae_mapOrZero_iff.mpr
  intro mc
  rw [condDistribOrZero_eq mc measurable_id.aemeasurable, condDistribOrZero_eq mc my.aemeasurable]
  exact given_map_of_aemeasurable mc my

lemma Contract.indep (hT : Contract μ c y T)
    (mc : Measurable c) (my : Measurable y) (mv : Measurable v)
    (ht : Measurable[mZ.comap c] (v ∘ T)) :
    ∀ᵐ z ∂μ.map c, IndepFun y v (condDistrib id c μ z) := by
  filter_upwards [given_map_of_aemeasurable mc.aemeasurable my, given_map_of_aemeasurable mc.aemeasurable mv, given_map_of_aemeasurable mc.aemeasurable (my.prodMk mv), hT.joint mc my mv ht]
    with z hy hv hyv hj
  rw [indepFun_iff_map_prod_eq_prod_map_map my.aemeasurable mv.aemeasurable, hyv,
    hy, hv, hj, Kernel.prod_apply]

lemma given_map_indep (mc : Measurable c) (my : Measurable y)
    (hi : IndepFun c y μ) :
    ∀ᵐ z ∂μ.map c, (condDistrib id c μ z).map y = μ.map y := by
  have e : condDistrib y c μ =ᵐ[μ.map c] ⇑(Kernel.const Z (μ.map y)) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mc my
    rw [Measure.compProd_const]
    exact (indepFun_iff_map_prod_eq_prod_map_map mc.aemeasurable my.aemeasurable).mp hi
  filter_upwards [given_map_of_aemeasurable mc.aemeasurable my, e] with z h h'
  exact h.trans h'

lemma given_ae (mc : Measurable c)
    {p : Z → Ω → Prop} (hp : MeasurableSet {a : Z × Ω | p a.1 a.2})
    (h : ∀ᵐ ω ∂μ, p (c ω) ω) :
    ∀ᵐ z ∂μ.map c, ∀ᵐ ω ∂condDistrib id c μ z, p z ω := by
  apply Measure.ae_ae_of_ae_compProd (p := fun a ↦ p a.1 a.2)
  rw [compProd_map_condDistrib mc.aemeasurable measurable_id.aemeasurable]
  exact (ae_map_iff (mc.prodMk measurable_id).aemeasurable hp).mpr h

end OAI.Probability.Langlands.GridSpectrum
