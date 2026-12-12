module

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
## Everywhere disintegration

For compact metrizable spaces. Keeps support in closed fibers, and
preserves all continuous invariances acting on the target.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Patch

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Topology

variable {X Y Z : Type*}

/-- A continuous surjection from a compact metrizable space admits
a Borel section. -/
public lemma selector
    [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : Z → X} (hc : Continuous f) (hs : Function.Surjective f) :
    ∃ s : X → Z, Measurable s ∧ Function.RightInverse s f := by
  cases isEmpty_or_nonempty X
  · exact ⟨isEmptyElim, measurable_of_countable _, fun x => isEmptyElim x⟩
  have : Nonempty Z := hs.nonempty
  let := metrizableSpaceMetric Z
  obtain ⟨g,c,h⟩ := exists_nat_bool_continuous_surjective_of_compact Z
  let p := g ∘ cantorSetHomeomorphNatToBool
  have cp : Continuous p := c.comp cantorSetHomeomorphNatToBool.continuous
  have fp := hs.comp (h.comp cantorSetHomeomorphNatToBool.surjective)
  have : CompactSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.compactSpace
  choose s mem low using fun x : X =>
    (isClosed_singleton.preimage (hc.comp cp)).isCompact.exists_isMinOn
      (show ((f ∘ p) ⁻¹' {x}).Nonempty from fp x)
      continuous_subtype_val.continuousOn
  have ms : Measurable s := by
    suffices Measurable (fun x => (s x).val) from this.subtype_mk
    refine measurable_of_Iic fun r => ?_
    rw [show (fun x => (s x).val) ⁻¹' Set.Iic r =
        (f ∘ p) '' (Subtype.val ⁻¹' Set.Iic r) by
      ext x
      constructor
      · exact fun h => ⟨s x,h,mem x⟩
      · rintro ⟨y,hy,e⟩
        exact le_trans (show (s x).val ≤ y.val from low x e) hy]
    exact ((isClosed_Iic.preimage continuous_subtype_val).isCompact.image
      (hc.comp cp)).isClosed.measurableSet
  exact ⟨p ∘ s, cp.measurable.comp ms, mem⟩

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] in
private lemma mass_lsc [TopologicalSpace Z] {f : Z → ProbabilityMeasure Y} (hc : Continuous f)
    {V : Set Y} (h : IsOpen V) :
    LowerSemicontinuous (fun z => (f z : Measure Y) V) :=
  fun _ => lowerSemicontinuousAt_iff_le_liminf.mpr
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc.continuousAt h)

omit [CompactSpace Y] in
private lemma mass_meas [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {f : Z → ProbabilityMeasure Y} (hc : Continuous f) :
    Measurable (fun z => (f z : Measure Y)) :=
  Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen fun _ h => (mass_lsc hc h).measurable

omit [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Closed fibers for support. -/
private lemma closed_fibers {W : Set (X × Y)} (h : IsClosed W) :
    IsClosed {z : X × ProbabilityMeasure Y | ∀ y ∈ z.2.toMeasure.support, (z.1,y) ∈ W} := by
  refine isOpen_compl_iff.mp (isOpen_prod_iff.mpr ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
  rintro x ρ ⟨y,hy,nw⟩
  obtain ⟨U,V,hu,hv,hx,hy',sub⟩ := isOpen_prod_iff.mp h.isOpen_compl _ _ nw
  refine ⟨U,_,hu,(mass_lsc continuous_id hv).isOpen_preimage 0,hx,
    (Measure.mem_support_iff_forall _).mp hy _ (hv.mem_nhds hy'), ?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb : 0 < b.toMeasure V⟩ hs
  have m : ∀ᵐ y ∂b.toMeasure, y ∉ V :=
    mem_of_superset Measure.support_mem_ae fun y hy hy' => sub ⟨ha,hy'⟩ (hs y hy)
  exact hb.ne' (by simpa [ae_iff] using m)

private lemma lift {W : Set (X × ProbabilityMeasure Y)} (hw : IsClosed W)
    (hs : ∀ x, ∃ ρ, (x,ρ) ∈ W) :
    ∃ g : X → ProbabilityMeasure Y,
      Measurable (fun x => (g x : Measure Y)) ∧ ∀ x, (x,g x) ∈ W := by
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  have : CompactSpace W := isCompact_iff_compactSpace.mp hw.isCompact
  have fs : Function.Surjective (fun z : W => z.val.1) := by
    intro x
    obtain ⟨ρ,h⟩ := hs x
    exact ⟨⟨(x,ρ),h⟩,rfl⟩
  obtain ⟨s,m,h⟩ := selector continuous_subtype_val.fst fs
  exact ⟨fun x => (s x).val.2, (mass_meas continuous_subtype_val.snd).comp m, fun x => by
    simpa only [h x] using (show ((s x).val.1, (s x).val.2) ∈ W from (s x).property)⟩

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] in
private lemma joint [TopologicalSpace Z] [SecondCountableTopology Z]
    {μ : Measure X} {g : X → Z} {I : Type*} {C : I → Set Z}
    (h : ∀ i, IsClosed (C i)) (m : ∀ i, ∀ᵐ x ∂μ, g x ∈ C i) :
    ∀ᵐ x ∂μ, g x ∈ ⋂ i, C i := by
  obtain ⟨T, ht, e⟩ := isOpen_iUnion_countable _ fun i => (h i).isOpen_compl
  have sub : ∀ᵐ x ∂μ, ∀ i ∈ T, g x ∈ C i := (ae_ball_iff ht).mpr fun i _ => m i
  refine sub.mono fun x hx => ?_
  rw [← Set.notMem_compl_iff, Set.compl_iInter, ← e]
  simpa using hx

/-- Disintegrate over a full-support marginal, preserving support and
a family of continuous invariances on **every** fiber. -/
public theorem patch
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (hfull : ∀ x, x ∈ ρ.fst.support)
    {I : Type*} {T : I → Y → Y}
    (hc : ∀ i, Continuous (T i)) (hi : ∀ i, ρ.map (Prod.map id (T i)) = ρ) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧
      ρ.fst ⊗ₘ κ = ρ ∧
      (∀ x y, y ∈ (κ x).support → (x,y) ∈ ρ.support) ∧
      (∀ i x, (κ x).map (T i) = κ x) := by
  classical
  have : PolishSpace Y := by let := metrizableSpaceMetric Y; infer_instance
  have : Nonempty Y :=
    let z := (Eventually.of_forall (f := ae ρ) fun _ => trivial).exists.choose
    ⟨z.2⟩
  let k : X → ProbabilityMeasure Y := fun x => ⟨ρ.condKernel x,inferInstance⟩
  have hk := ρ.disintegrate ρ.condKernel
  let C (i) : Set (X × ProbabilityMeasure Y) :=
    {z | z.2.map (T i) = z.2}
  have cc i : IsClosed (C i) :=
    isClosed_eq ((ProbabilityMeasure.continuous_map (hc i)).comp continuous_snd)
      continuous_snd
  have mc : ∀ᵐ x ∂ρ.fst, (x,k x) ∈ ⋂ i, C i := by
    refine joint cc fun i => ?_
    have e : ρ = ρ.fst ⊗ₘ (ρ.condKernel.map (T i)) := by
      rw [Measure.compProd_map (hc i).measurable, hk, hi]
    have := Kernel.IsMarkovKernel.map ρ.condKernel (hc i).measurable
    refine (eq_condKernel_of_measure_eq_compProd _ e).mono fun x ex => ?_
    rw [Kernel.map_apply _ (hc i).measurable] at ex
    exact Subtype.ext ex
  let W : Set (X × ProbabilityMeasure Y) :=
    {z | ∀ y ∈ z.2.toMeasure.support, (z.1,y) ∈ ρ.support} ∩ ⋂ i, C i
  have cw : IsClosed W :=
    (closed_fibers Measure.isClosed_support).inter (isClosed_iInter cc)
  have mw : ∀ᵐ x ∂ρ.fst, (x,k x) ∈ W := by
    have mj : ∀ᵐ x ∂ρ.fst, ∀ᵐ y ∂ρ.condKernel x, (x,y) ∈ ρ.support := by
      apply (Measure.ae_compProd_iff Measure.isClosed_support.measurableSet).mp
      rw [hk]
      exact Measure.support_mem_ae
    exact (mj.and mc).mono fun x m => ⟨fun y hy => Measure.support_subset_of_isClosed
      (Measure.isClosed_support.preimage (continuous_const.prodMk continuous_id)) m.1 hy, m.2⟩
  have fill x : ∃ ν, (x,ν) ∈ W := by
    have e : x ∈ Prod.fst '' W :=
      Measure.support_subset_of_isClosed (cw.isCompact.image continuous_fst).isClosed
        (mem_of_superset mw fun _ h => ⟨_,h,rfl⟩) (hfull x)
    obtain ⟨⟨x,y⟩, h, rfl⟩ := e
    exact ⟨y,h⟩
  obtain ⟨f,m,hf⟩ := lift cw fill
  obtain ⟨bad,sub,bm,bn⟩ := exists_measurable_superset_of_null (ae_iff.mp mw)
  let g x := if x ∈ bad then f x else k x
  have gm : Measurable (fun x => (g x : Measure Y)) := by
    simp only [g,apply_ite ProbabilityMeasure.toMeasure]
    exact Measurable.ite bm m ρ.condKernel.measurable
  have gw x : (x,g x) ∈ W := by
    unfold g
    split
    · exact hf x
    · rename_i h; exact not_not.mp fun hn => h (sub hn)
  let κ : Kernel X Y := ⟨_,gm⟩
  have mk : IsMarkovKernel κ := ⟨fun x => (g x).2⟩
  refine ⟨κ,mk, (Measure.compProd_congr ?_).trans hk,
    fun x => (gw x).1, fun i x => ?_⟩
  · have mb : ∀ᵐ x ∂ρ.fst, x ∉ bad := by simpa [ae_iff] using bn
    exact mb.mono fun x h => congrArg ProbabilityMeasure.toMeasure (ite_eq_right h)
  · exact congrArg ProbabilityMeasure.toMeasure (Set.mem_iInter.mp (gw x).2 i)

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Patch
