module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Weak
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.BM

/-! Fixed-marginal limit for Borel tests, by adjoining their graphs. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {X Y Z ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
  {u : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X} {l : Filter ι}
  {π : X → Y} {ν : Measure Y}

lemma weak_graph (hu : Tendsto u l (𝓝 m))
    (hc : Continuous π) (hπ : ∀ᶠ i in l, (u i).toMeasure.map π = ν)
    {a : Y → Z} (ha : Measurable a) :
    let g x := (x, a (π x))
    have _hg : Measurable g := measurable_id.prodMk (ha.comp hc.measurable)
    Tendsto (fun i => (u i).map g) l (𝓝 (m.map g)) := by
  intro g hg
  rw [tendsto_iff_ultrafilter]
  intro p hp
  let u' i := (u i).map g
  obtain ⟨m', hm⟩ := exists_weak p u'
  have hm1 : m'.toMeasure.map Prod.fst = m.toMeasure := by
    let := TopologicalSpace.metrizableSpaceMetric X
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm continuous_fst
    have e (i) : (u' i).map Prod.fst = u i := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((u i).toMeasure.map g).map Prod.fst = _
      rw [Measure.map_map measurable_fst hg]
      exact Measure.map_id
    simp only [e] at h
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h (hu.mono_left hp))
  let π' : X × Z → Y × Z := fun x => (π x.1, x.2)
  have hc' : Continuous π' := by unfold π'; fun_prop
  let g' := fun y => (y, a y)
  have hg' : Measurable g' := by unfold g'; fun_prop
  have hm2 : m'.toMeasure.map π' = ν.map g' := by
    refine weak_map hm hc' ((hπ.filter_mono hp).mono fun i hi => ?_)
    change ((u i).toMeasure.map g).map _ = _
    rw [Measure.map_map hc'.measurable hg, ← hi, Measure.map_map hg' hc.measurable]
    rfl
  have hae : ∀ᵐ x ∂m'.toMeasure, a (π x.1) = x.2 := by
    refine ae_of_ae_map (p := fun y => a y.1 = y.2) hc'.measurable.aemeasurable ?_
    rw [hm2, ae_map_iff hg'.aemeasurable (by exact measurableSet_eq_fun (ha.comp measurable_fst) measurable_snd)]
    exact Eventually.of_forall fun _ => rfl
  have eq : m.map g = m' := by
    apply ProbabilityMeasure.toMeasure_injective
    change m.toMeasure.map g = _
    rw [← hm1, Measure.map_map hg measurable_fst]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact hae.mono fun x he => by exact Prod.ext rfl he
  exact eq.symm ▸ hm

private lemma test_graph (hu : Tendsto u l (𝓝 m))
    (hc : Continuous π) (hπ : ∀ᶠ i in l, (u i).toMeasure.map π = ν)
    {a : Y → ℝ} (ha : BM a) {d : X → ℝ} (hd : Continuous d) :
    Tendsto (fun i => ∫ x, d x * a (π x) ∂(u i).toMeasure) l
      (𝓝 (∫ x, d x * a (π x) ∂m.toMeasure)) := by
  obtain ⟨R,hR⟩ := ha.bdd
  let a' := fun y => (⟨a y, abs_le.mp (hR y)⟩ : Set.Icc (-R) R)
  have ha' : Measurable a' := ha.meas.subtype_mk
  let g x := (x, a' (π x))
  have hg : Measurable g := measurable_id.prodMk (ha'.comp hc.measurable)
  let d' := fun x : X × Set.Icc (-R) R => d x.1 * x.2.val
  have hd' : Continuous d' := by unfold d'; fun_prop
  have eq (m : ProbabilityMeasure X) :
      (∫ x, d x * a (π x) ∂m.toMeasure) =
      ∫ x, d' x ∂(m.map g).toMeasure :=
    (integral_map hg.aemeasurable hd'.aestronglyMeasurable).symm
  simp_rw [eq]
  exact weak_test (weak_graph hu hc hπ ha') hd'

/-- Two Borel tests, each seeing a fixed marginal. -/
lemma weak_pair (hu : Tendsto u l (𝓝 m))
    (hc : Continuous π) (hπ : ∀ᶠ i in l, (u i).toMeasure.map π = ν)
    {σ : X → Y} {η} (hc' : Continuous σ) (hσ : ∀ᶠ i in l, (u i).toMeasure.map σ = η)
    {a b : Y → ℝ} (ha : BM a) (hb : BM b) {d : X → ℝ} (hd : Continuous d) :
    Tendsto (fun i => ∫ x, d x * a (π x) * b (σ x) ∂(u i).toMeasure) l
      (𝓝 (∫ x, d x * a (π x) * b (σ x) ∂m.toMeasure)) := by
  obtain ⟨R,hR⟩ := ha.bdd
  let a' := fun y => (⟨a y, abs_le.mp (hR y)⟩ : Set.Icc (-R) R)
  have ha' : Measurable a' := ha.meas.subtype_mk
  let g x := (x, a' (π x))
  have hg : Measurable g := measurable_id.prodMk (ha'.comp hc.measurable)
  let d' := fun x : X × Set.Icc (-R) R => d x.1 * x.2.val
  have hd' : Continuous d' := by unfold d'; fun_prop
  let σ' := fun x : X × Set.Icc (-R) R => σ x.1
  have cs : Continuous σ' := by unfold σ'; fun_prop
  have eq (m : ProbabilityMeasure X) :
      (∫ x, d x * a (π x) * b (σ x) ∂m.toMeasure) =
      ∫ x, d' x * b (σ' x) ∂(m.map g).toMeasure :=
    (integral_map hg.aemeasurable
      (hd'.measurable.mul (hb.meas.comp cs.measurable)).aestronglyMeasurable).symm
  simp_rw [eq]
  refine test_graph (weak_graph hu hc hπ ha') cs (ν := η) ?_ hb hd'
  filter_upwards [hσ] with i hi
  exact (Measure.map_map cs.measurable hg).trans hi

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
