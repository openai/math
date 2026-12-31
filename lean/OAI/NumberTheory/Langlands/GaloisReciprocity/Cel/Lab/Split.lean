module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Lab
import OAI.MeasureTheory.Langlands.BorelSections

/-!
# Splitting Haar along the open subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


namespace Lab

open MeasureTheory.Langlands

variable {x y : L.G}

@[simp] lemma raw_coe (a : L.A) : L.raw a = .inl (L.q a) := by simp [raw, a.property]

lemma raw_of_notMem (hx : x ∉ L.A) : L.raw x = .inr () := by simp [raw, hx]

universe u_1 in
@[simp] lemma extend_coe {T : Type u_1} (f : L.H → T) (b : T) (a : L.A) :
    L.extend f b a = f (L.q a) := by simp [extend]

universe u_1 in
lemma extend_blank {T : Type u_1} (f : L.H → T) (b : T) (hx : x ∉ L.A) :
    L.extend f b x = b := by simp [extend, raw_of_notMem hx]

@[simp] lemma label_eq : L.label x = L.label y ↔ L.raw x = L.raw y := Subtype.ext_iff

@[elab_as_elim]
lemma byAdmission {P : L.G → Prop} (yes : ∀ a : L.A, P a)
    (no : ∀ x ∉ L.A, P x) (x : L.G) : P x := by
  by_cases h : x ∈ L.A
  · exact yes ⟨x, h⟩
  · exact no x h

variable (L)

lemma finiteIndex : L.A.toSubgroup.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

lemma one_le : 1 ≤ L.r := by
  let := L.finiteIndex
  have : 0 < L.A.toSubgroup.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  unfold r
  exact_mod_cast this

lemma pos : 0 < L.r := lt_of_lt_of_le zero_lt_one L.one_le

lemma two_le (h : 1 < L.r) : 2 ≤ L.r := by
  unfold r at *
  norm_cast at *

lemma admit_all (h : L.r = 1) (x : L.G) : x ∈ L.A := by
  have : L.A.toSubgroup = ⊤ := Subgroup.index_eq_one.mp (by unfold r at h; exact_mod_cast h)
  change x ∈ L.A.toSubgroup
  simp [this]

@[fun_prop] lemma continuous_raw : Continuous L.raw := by
  have h₁ : ContinuousOn L.raw (L.A : Set L.G) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (L.A : Set L.G).domRestrict L.raw = fun a => Sum.inl (L.q a) := funext raw_coe
    rw [this]
    exact continuous_inl.comp L.q.continuous
  have h₂ : ContinuousOn L.raw (L.A : Set L.G)ᶜ :=
    continuousOn_const.congr fun _ h => raw_of_notMem h
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x ∈ L.A
  · exact h₁.continuousAt (L.A.isOpen.mem_nhds h)
  · exact h₂.continuousAt (L.A.isClosed.isOpen_compl.mem_nhds h)

@[fun_prop] lemma continuous_label : Continuous L.label :=
  L.continuous_raw.subtype_mk _

lemma label_surjective : Surjective L.label := Set.rangeFactorization_surjective

lemma cell_compactSpace : CompactSpace L.Cell :=
  isCompact_iff_compactSpace.mp (isCompact_range L.continuous_raw)

universe u_1 in
@[fun_prop]
lemma continuous_extend {T : Type u_1} [TopologicalSpace T] (b : T) {f : L.H → T} (hf : Continuous f) :
    Continuous (L.extend f b) := by
  exact (hf.sumElim continuous_const).comp L.continuous_raw

lemma admitted_size :
    ENNReal.ofReal L.r * (haarProb L.G) L.A = 1 := by
  let := L.finiteIndex
  simpa [r] using MeasureTheory.Subgroup.index_mul_measure L.A.toSubgroup
    L.A.isOpen.measurableSet (haarProb L.G)

lemma map_haar :
    (haarProb L.A).map Subtype.val =
      ENNReal.ofReal L.r • (haarProb L.G).restrict L.A := by
  have h := L.A.isOpen.measurableSet
  let μ : Measure L.A := Measure.comap Subtype.val (haarProb L.G)
  have : μ.IsMulLeftInvariant := Measure.IsMulLeftInvariant.comap _
    (f := L.A.toSubgroup.subtype) (MeasurableEmbedding.subtype_coe h)
  have : IsProbabilityMeasure (ENNReal.ofReal L.r • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    unfold μ
    erw [(MeasurableEmbedding.subtype_coe h).comap_apply, image_univ, Subtype.range_coe]
    exact L.admitted_size
  erw [← eq_haarProb (ENNReal.ofReal L.r • μ), Measure.map_smul _ measurable_subtype_coe.aemeasurable, map_comap_subtype_coe h]

instance : BorelSpace (L.H ⊕ Unit) := by
  constructor
  apply le_antisymm
  · rintro s ⟨hl, hr⟩
    let := borel (L.H ⊕ Unit)
    have : BorelSpace (L.H ⊕ Unit) := ⟨rfl⟩
    have il : MeasurableEmbedding (Sum.inl : L.H → L.H ⊕ Unit) :=
      (continuous_inl.isClosedEmbedding Sum.inl_injective).measurableEmbedding
    have ir : MeasurableEmbedding (Sum.inr : Unit → L.H ⊕ Unit) :=
      (continuous_inr.isClosedEmbedding Sum.inr_injective).measurableEmbedding
    rw [show s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) by
      ext (x|x) <;> simp; exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩]
    exact (il.measurableSet_image' hl).union (ir.measurableSet_image' hr)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    change IsOpen s at hs
    exact ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩

lemma sigma :
    (haarProb L.G).map L.raw =
      (ENNReal.ofReal L.r)⁻¹ • (haarProb L.H).map Sum.inl +
      (1 - (ENNReal.ofReal L.r)⁻¹) • Measure.dirac (.inr ()) := by
  have h := L.A.isOpen.measurableSet
  have hm := L.continuous_raw.measurable
  rw [← Measure.restrict_add_restrict_compl (μ := haarProb L.G) h, Measure.map_add _ _ hm]
  congr 1
  · have hx : (haarProb L.G).restrict L.A =
        (ENNReal.ofReal L.r)⁻¹ • (haarProb L.A).map Subtype.val := by
      rw [L.map_haar, smul_smul, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr L.pos).ne' ENNReal.ofReal_ne_top, one_smul]
    have hq := haarProb_preserving L.q L.onto
    have he : L.raw ∘ Subtype.val = Sum.inl ∘ L.q := funext raw_coe
    rw [hx, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_subtype_coe, he,
      ← Measure.map_map measurable_inl hq.measurable, hq.map_eq]
  · have he : L.raw =ᵐ[(haarProb L.G).restrict (L.A : Set L.G)ᶜ] fun _ => Sum.inr () :=
      (ae_restrict_mem h.compl).mono fun _ hx => raw_of_notMem hx
    rw [Measure.map_congr he, Measure.map_const, Measure.restrict_apply_univ,
      measure_compl h (measure_ne_top _ _), measure_univ,
      ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans L.admitted_size)]

/-- Port a function to the open subgroup scaled for Haar integrals. -/
def port (f : L.H → ℂ) : L.G → ℂ := L.r • L.extend f 0

variable {L}

@[simp] lemma port_coe (f : L.H → ℂ) (a : L.A) :
    L.port f a = L.r * f (L.q a) := by simp [port, Complex.real_smul]

lemma port_blank (f : L.H → ℂ) (hx : x ∉ L.A) : L.port f x = 0 := by
  simp [port, extend_blank _ _ hx]

lemma port_integral_mul {g : L.G → ℂ} (f : L.H → ℂ) :
    (∫ x, L.port f x * g x ∂haarProb L.G) =
      ∫ a : L.A, f (L.q a) * g a ∂haarProb L.A := by
  have h := L.A.isOpen.measurableSet
  let u := fun x => L.extend f 0 x * g x
  have he : (fun x => L.port f x * g x) =
      fun x => L.r • ((L.A : Set L.G).indicator u x) := by
    funext x
    by_cases hx : x ∈ L.A
    · rw [indicator_of_mem hx]; simp [u, port, mul_assoc]
    · rw [indicator_of_notMem hx, port_blank f hx]
      simp
  rw [he, integral_smul, integral_indicator h, ← ENNReal.toReal_ofReal L.pos.le,
    ← integral_smul_measure, ← L.map_haar,
    (show MeasurableEmbedding (Subtype.val : L.A → _) from MeasurableEmbedding.subtype_coe h).integral_map]
  simp [u]

lemma integral_q {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : L.H → E} (hf : AEStronglyMeasurable f (haarProb L.H)) :
    (∫ a, f (L.q a) ∂haarProb L.A) = ∫ x, f x ∂haarProb L.H := by
  have hq := haarProb_preserving L.q L.onto
  rw [← hq.map_eq] at hf ⊢
  exact (integral_map hq.measurable.aemeasurable hf).symm

lemma integral_port {f : L.H → ℂ} (hf : Measurable f) :
    (∫ x, L.port f x ∂haarProb L.G) = ∫ x, f x ∂haarProb L.H := by
  simpa [integral_q hf.aestronglyMeasurable] using port_integral_mul (g := 1) f

lemma q_section (L : Lab) : ∃ s, Measurable s ∧ RightInverse s L.q := by
  obtain ⟨s, hs, he⟩ := measurable_section L.q.continuous
  refine ⟨s, hs, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := L.onto y
  exact he a

end Lab

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
