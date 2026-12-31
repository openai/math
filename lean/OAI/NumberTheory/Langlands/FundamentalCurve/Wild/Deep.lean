module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Data
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure

/-!
# Positive-depth subgroup and its measure
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open MeasureTheory.Langlands

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

omit [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] in
lemma deep_le : deep V ≤ inertia V := by
  rintro x ⟨r,-,h⟩
  exact ram_le V r h

instance : (deep V).Normal where
  conj_mem := by
    rintro x ⟨r,h,hx⟩ y
    exact ⟨r,h,Subgroup.Normal.conj_mem inferInstance x hx y⟩

omit [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] in
private lemma deep_eq :
    (deep V : Set V) = ⋃ q : {q : ℚ // (0 : ℝ) < q}, (ram (W := V) q.val : Set V) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨r,h,hx⟩
    obtain ⟨q,p,e⟩ := exists_rat_btwn h
    exact ⟨⟨q,p⟩,UpperRam.antitone e.le hx⟩
  · rintro ⟨q,h⟩
    exact ⟨_,q.2,h⟩

omit [T2Space V] [SecondCountableTopology V] [LocallyCompactSpace V] in
lemma measurableSet_deep : MeasurableSet (deep V : Set V) := by
  rw [deep_eq]
  exact MeasurableSet.iUnion fun q => (UpperRam.closed _).measurableSet

omit [T2Space V] [SecondCountableTopology V] [LocallyCompactSpace V] in
lemma Rich.null (h : Rich V) : subHaar (inertia V) (deep V : Set V) = 0 := by
  rw [deep_eq,← ram_zero]
  exact measure_iUnion_null fun q => h.thin _ _ le_rfl q.2


lemma wild_ae_deep : ∀ᵐ x ∂wildMeasure V, x ∈ deep V := by
  rw [ae_iff]
  change wildMeasure V (deep V : Set V)ᶜ = 0
  rw [wildMeasure_apply _ measurableSet_deep.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact ae_iff.mp (show ∀ᵐ x ∂subHaar (ram r), x ∈ deep V from
    (ae_subHaar _).mono fun _ hx => ⟨_,hr,hx⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
