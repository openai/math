module

public import OAI.NumberTheory.Langlands.RestrictedProduct.ProductMeasure

/-!
# Mapping restricted product measures; Haar measures
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}

local notation "P" => Πʳ i, [R i, A i]

variable [∀ i, TopologicalSpace (R i)] [∀ i, MeasurableSpace (R i)]
  [∀ i, BorelSpace (R i)] {μ : (i : ι) → Measure (R i)}

namespace IsProductMeasure

section

variable {ν : Measure (RestrictedProduct R A cofinite)}

omit [∀ i, BorelSpace (R i)] in
theorem map {S : ι → Type*} {B : (i : ι) → Set (S i)}
    [Countable ι] [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, BorelSpace (S i)] {μ' : (i : ι) → Measure (S i)}
    (h : IsProductMeasure A μ ν)
    {F : P → Πʳ i, [S i, B i]} (hF : Measurable F) (f : ∀ i, R i → S i)
    (he : ∀ x i, F x i = f i (x i))
    (hf : ∀ i, MeasurePreserving (f i) (μ i) (μ' i))
    (hB : ∀ᶠ i in cofinite, f i ⁻¹' B i = A i) :
    IsProductMeasure B μ' (ν.map F) := by
  intro s ms hs
  rw [← box, Measure.map_apply hF (measurable_box ms)]
  have : F ⁻¹' box B s = box A (fun i => f i ⁻¹' s i) := by ext; simp [box, he]
  rw [this, box, h _ (fun i => (hf i).measurable (ms i))]
  · exact tprod_congr fun i => (hf i).measure_preimage (ms i).nullMeasurableSet
  · filter_upwards [hs, hB] with i hi hi'
    rw [hi, hi']

theorem isOpenPosMeasure [∀ i, (μ i).IsOpenPosMeasure]
    (h : IsProductMeasure A μ ν) (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) :
    ν.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x, hx⟩
  obtain ⟨s, ms, xs, hs, sub⟩ := exists_box hA (hU.mem_nhds hx)
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono sub))
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite (hs.and hμ)
  rw [h _ (fun i => (ms i).measurableSet) hs, tprod_eq_prod (s := S), pos_iff_ne_zero]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => ((ms i).measure_pos _ ⟨_, xs i⟩).ne'
  · intro i hi
    rw [(hS i hi).1, (hS i hi).2]

theorem isLocallyFiniteMeasure [∀ i, IsLocallyFiniteMeasure (μ i)]
    (h : IsProductMeasure A μ ν) (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) :
    IsLocallyFiniteMeasure ν := by
  classical
  constructor
  intro x
  choose t xt mt ht using fun i => (μ i).exists_isOpen_measure_lt_top (x i)
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite (x.eventually.and hμ)
  let s i := if i ∈ S then t i else A i
  have ms i : IsOpen (s i) := by
    unfold s
    split
    · exact mt _
    · exact hA _
  have hs : ∀ᶠ i in cofinite, s i = A i :=
    mem_of_superset S.finite_toSet.compl_mem_cofinite fun _ hi => ite_eq_right hi
  refine ⟨_, (isOpen_box hA ms hs).mem_nhds ?_, ?_⟩
  · intro i
    unfold s
    split
    · exact xt _
    · exact (hS i ‹_›).1
  · rw [h s (fun i => (ms i).measurableSet) hs, tprod_eq_prod (s := S)]
    · exact ENNReal.prod_lt_top fun i hi => by simpa [s, hi] using ht i
    · intro i hi
      simp [s, hi, (hS i hi).2]

end

variable {S : ι → Type*} [∀ i, SetLike (S i) (R i)] {B : (i : ι) → S i}
  [Countable ι] [∀ i, SecondCountableTopology (R i)]
  [∀ i, Group (R i)] [∀ i, SubgroupClass (S i) (R i)]
  [∀ i, IsTopologicalGroup (R i)]
  {ν : Measure (Πʳ i, [R i, B i])}

@[to_additive]
theorem isMulLeftInvariant [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsMulLeftInvariant]
    (h : IsProductMeasure _ μ ν) (hB : ∀ i, IsOpen (B i : Set (R i)))
    (hμ : ∀ᶠ i in cofinite, μ i (B i) = 1) :
    ν.IsMulLeftInvariant := by
  have : Fact (∀ i, IsOpen (B i : Set (R i))) := ⟨hB⟩
  constructor
  intro g
  refine (h.unique hB hμ (h.map (measurable_const_mul g) (fun i => (g i * ·))
    (fun _ _ => rfl) (fun i => measurePreserving_mul_left _ _) ?_)).symm
  filter_upwards [g.eventually] with i hi
  exact Set.ext fun _ => mul_mem_cancel_left hi

@[to_additive]
theorem isMulRightInvariant [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsMulRightInvariant]
    (h : IsProductMeasure _ μ ν) (hB : ∀ i, IsOpen (B i : Set (R i)))
    (hμ : ∀ᶠ i in cofinite, μ i (B i) = 1) :
    ν.IsMulRightInvariant := by
  have : Fact (∀ i, IsOpen (B i : Set (R i))) := ⟨hB⟩
  constructor
  intro g
  refine (h.unique hB hμ (h.map (measurable_mul_const g) (fun i => (· * g i))
    (fun _ _ => rfl) (fun i => measurePreserving_mul_right _ _) ?_)).symm
  filter_upwards [g.eventually] with i hi
  exact Set.ext fun _ => mul_mem_cancel_right hi

@[to_additive]
theorem isHaarMeasure [∀ i, LocallyCompactSpace (R i)] [∀ i, (μ i).IsHaarMeasure]
    (h : IsProductMeasure _ μ ν) (hB : ∀ i, IsOpen (B i : Set (R i)))
    (hμ : ∀ᶠ i in cofinite, μ i (B i) = 1) :
    ν.IsHaarMeasure := by
  have := h.isMulLeftInvariant hB hμ
  have := h.isOpenPosMeasure hB hμ
  have := h.isLocallyFiniteMeasure hB hμ
  exact .mk

end IsProductMeasure

@[to_additive]
theorem isHaarMeasure
    {S : ι → Type*} [∀ i, SetLike (S i) (R i)] {B : (i : ι) → S i}
    [Countable ι] [∀ i, SecondCountableTopology (R i)]
    [∀ i, Group (R i)] [∀ i, SubgroupClass (S i) (R i)]
    [∀ i, IsTopologicalGroup (R i)]
    [∀ i, LocallyCompactSpace (R i)] [∀ i, (μ i).IsHaarMeasure]
    (hB : ∀ i, IsOpen (B i : Set (R i)))
    (hμ : ∀ᶠ i in cofinite, μ i (B i) = 1) :
    (measure (fun i => (B i : Set (R i))) μ).IsHaarMeasure :=
  (isProductMeasure hB hμ).isHaarMeasure hB hμ

end OAI.NumberTheory.Langlands.RestrictedProduct
