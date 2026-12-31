module

public import OAI.NumberTheory.Langlands.HaarTransform

/-!
# Quotients by discrete groups
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {G H : Type*} [Group G] [Group H] {i : H →* G}

namespace DiscreteEmbedding

variable [TopologicalSpace G]

lemma isEmbedding [TopologicalSpace H] [DiscreteTopology H]
    (hi : DiscreteEmbedding i) : IsEmbedding i := by
  have hd : DiscreteTopology (Set.range i) := hi.discreteTopology
  let e : H ≃ₜ Set.range i :=
    { Equiv.ofInjective i hi.injective with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

lemma closed [IsTopologicalGroup G] [T2Space G] (hi : DiscreteEmbedding i) :
    IsClosed (Set.range i) := by
  have := hi.discreteTopology
  exact i.range.isClosed_of_discreteTopology

lemma isClosedEmbedding [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace H] [DiscreteTopology H]
    (hi : DiscreteEmbedding i) : IsClosedEmbedding i :=
  ⟨hi.isEmbedding, hi.closed⟩

lemma of_isEmbedding [TopologicalSpace H] [DiscreteTopology H] (hi : IsEmbedding i) :
    DiscreteEmbedding i :=
  ⟨hi.injective, hi.toHomeomorph.discreteTopology⟩

lemma countable [SecondCountableTopology G] (hi : DiscreteEmbedding i) : Countable H := by
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have := hi.isEmbedding.secondCountableTopology
  exact separableSpace_iff_countable.mp inferInstance

lemma exists_nhds (hi : DiscreteEmbedding i) :
    ∃ U ∈ 𝓝 (1 : G), ∀ h, i h ∈ U → h = 1 := by
  have := hi.discreteTopology
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set i.range))
  have h1 : (1 : i.range) ∈ Subtype.val ⁻¹' U := he.symm ▸ Set.mem_singleton _
  refine ⟨U, hU.mem_nhds h1, fun h hh ↦ ?_⟩
  have ht : (⟨i h, h, rfl⟩ : i.range) ∈ Subtype.val ⁻¹' U := hh
  rw [he, Set.mem_singleton_iff] at ht
  apply hi.injective
  rw [map_one]
  exact congrArg Subtype.val ht

lemma of_nhds [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : ∀ x, i x ∈ U → x = 1) : DiscreteEmbedding i := by
  refine ⟨(injective_iff_map_eq_one i).mpr
    (fun x hx ↦ h x (by rw [hx]; exact mem_of_mem_nhds hU)), ?_⟩
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_iff_mem_nhds]
  rintro y (rfl : y = 1)
  have hV : Subtype.val ⁻¹' U ∈ 𝓝 (1 : i.range) := continuous_subtype_val.continuousAt hU
  refine Filter.mem_of_superset hV ?_
  rintro ⟨_, x, rfl⟩ hx
  have hx' := h x hx
  exact Set.mem_singleton_iff.mpr (Subtype.ext (show i x = 1 by rw [hx', map_one]))

lemma comp [IsTopologicalGroup G] (hi : DiscreteEmbedding i)
    {K : Type*} [Group K] {j : K →* H} (hj : Function.Injective j) :
    DiscreteEmbedding (i.comp j) := by
  obtain ⟨U, hU, h⟩ := hi.exists_nhds
  exact of_nhds hU (fun x hx ↦ hj ((h _ hx).trans (map_one j).symm))

lemma of_comp [IsTopologicalGroup G] {G' : Type*} [Group G'] [TopologicalSpace G']
    {j : G →* G'} (h : DiscreteEmbedding (j.comp i)) (hj : Continuous j) :
    DiscreteEmbedding i := by
  obtain ⟨U, hU, h'⟩ := h.exists_nhds
  have hV : j ⁻¹' U ∈ 𝓝 (1 : G) := hj.continuousAt (by simpa using hU)
  exact of_nhds hV h'

end DiscreteEmbedding

variable [MeasurableSpace G] {dg ν ν' : Measure G}

section

variable [mH : MeasurableSpace H]

lemma dQHaar_eq [DiscreteMeasurableSpace H] (i : H →* G) (dg : Measure G) :
    dQHaar i dg = qHaar i count dg := by
  have e : mH = ⊤ :=
    top_unique (fun _ _ ↦ .of_discrete)
  rw [e]
  rfl

lemma IsDQHaar.isQHaar [MeasurableSingletonClass H]
    (h : IsDQHaar i dg ν) : IsQHaar i count dg ν := by
  constructor
  intro f hf
  simp_rw [lintegral_count]
  exact h.lintegral hf

lemma IsQHaar.isDQHaar [MeasurableSingletonClass H]
    (h : IsQHaar i count dg ν) : IsDQHaar i dg ν := by
  constructor
  intro f hf
  simpa only [lintegral_count] using h.lintegral hf

end

/-- Introduce local discrete topology and measurable space instances.
Use in proofs where these structures do *not* already exist. -/
macro "haar_discretize " t:term:max : tactic =>
  `(tactic| (
    let : TopologicalSpace $t := ⊥
    have : DiscreteTopology $t := ⟨rfl⟩
    let : MeasurableSpace $t := borel $t
    have : BorelSpace $t := ⟨rfl⟩))

section LC

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G]

section

variable (hi : DiscreteEmbedding i) (dg : Measure G) [IsHaarMeasure dg]
include hi

lemma isDQHaar_dQHaar : IsDQHaar i dg (dQHaar i dg) := by
  have := hi.countable
  haar_discretize H
  rw [dQHaar_eq]
  exact (isQHaar_qHaar hi.isClosedEmbedding count dg).isDQHaar

lemma ae_dQHaar : ae (dQHaar i dg) = ae dg := by
  have := hi.countable
  haar_discretize H
  rw [dQHaar_eq]
  exact ae_qHaar hi.isClosedEmbedding count dg

lemma dQHaar_openPos : IsOpenPosMeasure (dQHaar i dg) := by
  have := hi.countable
  haar_discretize H
  rw [dQHaar_eq]
  exact qHaar_openPos hi.isClosedEmbedding count dg

end

namespace IsDQHaar

variable {E : Type*} [TopologicalSpace E] [MulAction ℝ≥0 E]

lemma unique
    (h : IsDQHaar i dg ν) (h' : IsDQHaar i dg ν') (hi : DiscreteEmbedding i)
    {f : G → E} (hf : StronglyMeasurable f) (he : ∀ x g, f (i x * g) = f g) :
    IntegralEquiv ν f ν' f := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.unique h'.isQHaar hi.isClosedEmbedding hf (qEquivariant_iff.mpr he)

lemma subst (h : IsDQHaar i dg ν) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : X → G} (h' : IsDQHaar i dg (μ.map p))
    (hi : DiscreteEmbedding i) (hp : Measurable p)
    {f : G → E} (hf : StronglyMeasurable f) (he : ∀ x g, f (i x * g) = f g) :
    IntegralEquiv ν f μ (fun x ↦ f (p x)) :=
  (h.unique h' hi hf he).trans (IntegralEquiv.map hp hf)

lemma right [IsHaarMeasure dg] [ContinuousConstSMul ℝ≥0 E]
    (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i)
    {f : G → E} (hf : StronglyMeasurable f) (he : ∀ x g, f (i x * g) = f g) (y : G) :
    IntegralEquiv ν (fun g ↦ f (g * y)) ν (fun g ↦ modularCharacter y • f g) := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.right hi.isClosedEmbedding hf (qEquivariant_iff.mpr he) y

lemma right_unimodular [IsHaarMeasure dg] [Unimodular G]
    (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i)
    {f : G → E} (hf : StronglyMeasurable f) (he : ∀ x g, f (i x * g) = f g) (y : G) :
    IntegralEquiv ν (fun g ↦ f (g * y)) ν f := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.right_unimodular hi.isClosedEmbedding hf (qEquivariant_iff.mpr he) y

lemma locallyFinite [Countable H] [IsFiniteMeasureOnCompacts dg]
    (h : IsDQHaar i dg ν) : IsLocallyFiniteMeasure ν := by
  haar_discretize H
  exact h.isQHaar.locallyFinite continuous_of_discreteTopology

open scoped Pointwise in
omit [LocallyCompactSpace G] in
lemma saturate_lt_top [Countable H] [IsFiniteMeasureOnCompacts dg]
    (h : IsDQHaar i dg ν) {K : Set G} (hK : IsCompact K) :
    ν (Set.range i * K) < ⊤ := by
  haar_discretize H
  exact h.isQHaar.saturate_lt_top continuous_of_discreteTopology hK

end IsDQHaar

end LC

end OAI.NumberTheory.Langlands
