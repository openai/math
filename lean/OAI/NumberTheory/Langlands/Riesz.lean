module

public import OAI.NumberTheory.Langlands.FiniteOffOne
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Testing measures away from 1

On a second countable LCH space with a distinguished point 1 we represent a positive
functional on tests (e.g., smooth compactly supported functions, or cylindrical smooth
tests) by a measure away from 1. Cutoffs are all we require by way of density.

The proof combines M. Riesz extension (to arbitrary continuous tests) and
Riesz-Markov-Kakutani.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set Topology
open scoped ENNReal

variable {X : Type*} [One X] [TopologicalSpace X]

/-- A family of tests for measures off 1. Need not include signed functions. -/
structure TestsOffOne (P : (X → ℝ) → Prop) : Prop where
  continuous : ∀ {f}, P f → Continuous f
  compact : ∀ {f}, P f → HasCompactSupport f
  away : ∀ {f}, P f → 1 ∉ tsupport f
  bump : ∀ {K U : Set X}, IsCompact K → IsOpen U → 1 ∉ U → K ⊆ U →
    ∃ f, P f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ (∀ x ∈ K, f x = 1) ∧ tsupport f ⊆ U

variable {P : (X → ℝ) → Prop}

section Separation

/-- Separate a positive cone in function-times-money space with a hyperplane of slope one. -/
private lemma separator {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : PointedCone ℝ (E × ℝ))
    (h : ∀ r : ℝ, (0, r) ∈ s → 0 ≤ r)
    (dense : ∀ x : E, ∃ r, (x, r) ∈ s) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ x r, (x, r) ∈ s → 0 ≤ g x + r := by
  let t := (LinearMap.snd ℝ E ℝ).toPMap (Submodule.prod ⊥ ⊤)
  obtain ⟨g, he, hg⟩ := riesz_extension s t (by
    rintro ⟨⟨x, r⟩, hx⟩ hs
    have hx0 : x = 0 := hx.1
    subst x
    exact h r hs)
    (by
      rintro ⟨x, r⟩
      obtain ⟨u,hxu⟩ := dense x
      refine ⟨⟨(0, u - r),⟨rfl, trivial⟩⟩, ?_⟩
      simpa using hxu)
  refine ⟨g.comp (LinearMap.inl ..), fun x r hx => ?_⟩
  have hgr : g (0, r) = r := he ⟨(0, r), rfl, trivial⟩
  change 0 ≤ g (x,0) + r
  rw [← hgr, ← map_add]
  simpa using hg _ hx

end Separation

local notation "Punc" => ({1}ᶜ : Set X)
local notation "ι" => (Subtype.val : ↑Punc → X)
open scoped CompactlySupported

private lemma compactPre {K : Set X} (hk : IsCompact K) (hne : 1 ∉ K) :
    IsCompact (ι ⁻¹' K) := by
  have : K ⊆ range ι := by
    rw [Subtype.range_coe]
    exact subset_compl_singleton_iff.mpr hne
  rw [IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_of_subset this]
  exact hk

private lemma extend [T1Space X] (h : TestsOffOne P)
    (pz : P 0) (pa : ∀ {f g}, P f → P g → P (f + g))
    (ps : ∀ (t : ℝ) {f}, 0 ≤ t → P f → P (t • f))
    (φ : (X → ℝ) → ℝ)
    (add : ∀ {f g}, P f → P g → φ (f + g) = φ f + φ g)
    (smul : ∀ (t : ℝ) {f}, 0 ≤ t → P f → φ (t • f) = t * φ f)
    (mono : ∀ {f g}, P f → P g → f ≤ g → φ f ≤ φ g) :
    ∃ L : C_c(↑Punc, ℝ) →ₚ[ℝ] ℝ, ∀ f, P f →
      ∀ r : C_c(↑Punc, ℝ), (∀ x, r x = f x) → L r = φ f := by
  have z : φ 0 = 0 := by simpa using add pz pz
  let cone : PointedCone ℝ (C_c(↑Punc, ℝ) × ℝ) :=
    { carrier := {v | ∃ f g, P f ∧ P g ∧ (∀ x : Punc, f x - g x ≤ v.1 x) ∧ φ g - φ f ≤ v.2}
      zero_mem' := ⟨0, 0, pz, pz, fun _ => by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨f, g, hf, hg, hv, hφ⟩ ⟨f', g', hf', hg', hv', hφ'⟩
        refine ⟨_, _, pa hf hf', pa hg hg', fun x => ?_, ?_⟩
        · change f x + f' x - (g x + g' x) ≤ _
          rw [add_sub_add_comm]
          exact add_le_add (hv x) (hv' x)
        · rw [add hg hg', add hf hf', add_sub_add_comm]
          exact add_le_add hφ hφ'
      smul_mem' := by
        rintro ⟨t, ht⟩ a ⟨f, g, hf, hg, hv, hφ⟩
        refine ⟨_, _, ps t ht hf, ps t ht hg, fun x => ?_, ?_⟩
        · change t * _ - t * _ ≤ _
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hv x) ht
        · rw [smul t ht hg, smul t ht hf, ← mul_sub]
          exact mul_le_mul_of_nonneg_left hφ ht }
  obtain ⟨g, hg⟩ := separator cone (by
    rintro r ⟨f, g, hf, hg, hv, hφ⟩
    refine le_trans (sub_nonneg.mpr (mono hf hg ?_)) hφ
    intro x
    by_cases hx : x = 1
    · rw [hx, image_eq_zero_of_notMem_tsupport (h.away hf),
        image_eq_zero_of_notMem_tsupport (h.away hg)]
    · exact sub_nonpos.mp (hv ⟨x, hx⟩)) (by
    intro r
    obtain ⟨f, hf, hp, he, -⟩ := h.bump
      (r.hasCompactSupport.image continuous_subtype_val)
      (U := Punc) isClosed_singleton.isOpen_compl (by simp) (by
        rintro _ ⟨x, -, rfl⟩
        exact x.property)
    obtain ⟨m, hm⟩ := (r.hasCompactSupport.isCompact_range r.continuous).bddBelow
    refine ⟨_, 0, _, pz, ps |m| (abs_nonneg m) hf, fun x => ?_, le_rfl⟩
    change 0 - |m| * f x ≤ r x
    by_cases hx : x ∈ tsupport r
    · rw [he x ⟨x, hx, rfl⟩, mul_one, zero_sub]
      exact le_trans (neg_abs_le m) (hm (mem_range_self x))
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact sub_nonpos.mpr (mul_nonneg (abs_nonneg _) (hp x).1))
  refine ⟨⟨g, ?_⟩, fun f hf r hr => ?_⟩
  · intro f f' hle
    have := hg (f' - f) 0 ⟨0, 0, pz, pz, fun x => by
      rw [sub_self]; exact sub_nonneg.mpr (hle x), by simp⟩
    rwa [add_zero, map_sub, sub_nonneg] at this
  · apply le_antisymm
    · have := hg (-r) _ ⟨0, f, pz, hf, fun x => by simp [hr], le_rfl⟩
      rwa [z, sub_zero, map_neg, add_comm, ← sub_eq_add_neg, sub_nonneg] at this
    · have := hg r _ ⟨f, 0, hf, pz, fun x => by simp [hr], le_rfl⟩
      rwa [z, zero_sub, ← sub_eq_add_neg, sub_nonneg] at this

variable [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [LocallyCompactSpace X]

lemma TestsOffOne.exists_measure (h : TestsOffOne P)
    (pz : P 0) (pa : ∀ {f g}, P f → P g → P (f + g))
    (ps : ∀ (t : ℝ) {f}, 0 ≤ t → P f → P (t • f))
    (φ : (X → ℝ) → ℝ)
    (add : ∀ {f g}, P f → P g → φ (f + g) = φ f + φ g)
    (smul : ∀ (t : ℝ) {f}, 0 ≤ t → P f → φ (t • f) = t * φ f)
    (mono : ∀ {f g}, P f → P g → f ≤ g → φ f ≤ φ g) :
    ∃ μ : Measure X, FiniteOffOne μ ∧ ∀ f, P f → (∫ x, f x ∂μ) = φ f := by
  obtain ⟨L, e⟩ := extend h pz pa ps φ add smul mono
  have : LocallyCompactSpace ↑Punc := isClosed_singleton.isOpen_compl.locallyCompactSpace
  refine ⟨(RealRMK.rieszMeasure L).map ι, ⟨?_, ?_⟩, ?_⟩
  · have : ι ⁻¹' {1} = ∅ := eq_empty_iff_forall_notMem.mpr (fun x => x.prop)
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
      this, measure_empty]
  · intro K hk hn
    rw [Measure.map_apply measurable_subtype_coe hk.measurableSet]
    exact (compactPre hk hn).measure_lt_top
  · intro f hf
    let r : C_c(↑Punc, ℝ) := ⟨⟨_, (h.continuous hf).comp continuous_subtype_val⟩,
      HasCompactSupport.of_support_subset_isCompact
        (compactPre (h.compact hf) (h.away hf))
        (fun _ hx => subset_closure hx)⟩
    rw [integral_map measurable_subtype_coe.aemeasurable (h.continuous hf).aestronglyMeasurable]
    exact (RealRMK.integral_rieszMeasure L r).trans (e f hf r (fun _ => rfl))

variable [SecondCountableTopology X] {μ ν : Measure X}

lemma FiniteOffOne.le_of_integral (hμ : FiniteOffOne μ) (hν : FiniteOffOne ν)
    (h : TestsOffOne P)
    (hf : ∀ f, P f → 0 ≤ f → (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν)) :
    μ ≤ ν := by
  have hle (U : Set X) (hU : IsOpen U) (hne : 1 ∉ U) : μ U ≤ ν U := by
    let := hμ.innerRegular
    rw [hU.measurableSet.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hs => iSup_le fun hk => ?_
    obtain ⟨f, hp, h01, he, ht⟩ := h.bump hk hU hne hs
    have hp0 : 0 ≤ f := fun x => (h01 x).1
    have hlt := ENNReal.ofReal_le_ofReal (hf f hp hp0)
    have hl (m : Measure X) (hm : FiniteOffOne m) :=
      ofReal_integral_eq_lintegral_ofReal
        (hm.integrable (h.continuous hp) (h.compact hp) (h.away hp))
        (Filter.Eventually.of_forall hp0)
    rw [hl μ hμ, hl ν hν] at hlt
    rw [← lintegral_indicator_one hk.measurableSet, ← lintegral_indicator_one hU.measurableSet]
    refine le_trans (lintegral_mono ?_) (le_trans hlt (lintegral_mono ?_))
    · intro x
      by_cases hx : x ∈ K
      · simp [hx, he x hx]
      · simp [hx]
    · intro x
      by_cases hx : x ∈ U
      · simpa [hx] using ENNReal.ofReal_le_ofReal (h01 x).2
      · simp [hx, image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)]
  rw [← hμ.map_comap, ← hν.map_comap]
  have hei : MeasurableEmbedding ι :=
    .subtype_coe (measurableSet_singleton _).compl
  have : LocallyCompactSpace ↑Punc := isClosed_singleton.isOpen_compl.locallyCompactSpace
  let := hν.comap
  apply Measure.map_mono
  · intro s
    rw [s.measure_eq_iInf_isOpen (ν.comap ι)]
    refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => le_trans (measure_mono hs) ?_
    rw [hei.comap_apply, hei.comap_apply]
    apply hle _ (isClosed_singleton.isOpen_compl.isOpenMap_subtype_val _ hU)
    rintro ⟨x, -, hx⟩
    exact x.prop hx
  · exact hei.measurable

lemma FiniteOffOne.ext_of_integral (hμ : FiniteOffOne μ) (hν : FiniteOffOne ν)
    (h : TestsOffOne P)
    (hf : ∀ f, P f → (∫ x, f x ∂μ) = (∫ x, f x ∂ν)) :
    μ = ν :=
  le_antisymm
    (hμ.le_of_integral hν h (fun f hp _ => (hf f hp).le))
    (hν.le_of_integral hμ h (fun f hp _ => (hf f hp).ge))

end OAI.NumberTheory.Langlands
