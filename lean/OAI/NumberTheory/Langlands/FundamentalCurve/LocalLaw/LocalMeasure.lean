module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Test
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Comparing locally finite measures on an open set
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {U V : Set X} {μ ν : Measure X}
variable {f g : X → ℝ}

/-- Finite on compact subsets. -/
def LocFin (U : Set X) (μ : Measure X) : Prop :=
  ∀ ⦃K : Set X⦄, IsCompact K → K ⊆ U → μ K < ∞

lemma LocFin.mono (h : LocFin U μ) (hVU : V ⊆ U) : LocFin V μ :=
  fun _ hK hKV => h hK (hKV.trans hVU)

lemma LocFin.of_le (h : LocFin U μ) (h' : ν ≤ μ) : LocFin U ν :=
  fun _ hK hKU => (h' _).trans_lt (h hK hKU)

lemma LocFin.restrict (h : LocFin U μ) (hU : MeasurableSet U) :
    LocalOn U (μ.restrict U) :=
  ⟨by simp [hU], h.of_le Measure.restrict_le_self⟩

lemma LocFin.of_instance (U : Set X) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    LocFin U μ := fun _ hK _ => hK.measure_lt_top

lemma LocalOn.loc (h : LocalOn U μ) : LocFin U μ := h.fin

lemma LocalOn.ae (h : LocalOn U μ) : ∀ᵐ x ∂μ, x ∈ U := ae_iff.mpr h.outside

lemma LocalOn.restrict_eq (h : LocalOn U μ) : μ.restrict U = μ :=
  Measure.restrict_eq_self_of_ae_mem h.ae

lemma TestOn.restrict (hf : TestOn U f) (μ : Measure X) :
    ∫ x in U, f x ∂μ = ∫ x, f x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => not_ne_iff.mp (mt hf.mem hx))

variable [BorelSpace X]

lemma LocFin.integrable (h : LocFin U μ) (hf : TestOn U f) :
    Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
  have : IsFiniteMeasure (μ.restrict (tsupport f)) := by
    exact ⟨by rw [Measure.restrict_apply_univ]; exact h hf.compact hf.support⟩
  exact hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

omit [BorelSpace X] [T2Space X] in
lemma LocalOn.sigmaFinite (h : LocalOn U μ) (hU : IsOpen U) : SigmaFinite μ := by
  have := hU.locallyCompactSpace
  obtain ⟨K,c,e⟩ := (show IsSigmaCompact U from
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance)
  refine ⟨⟨fun n => K n ∪ Uᶜ, fun _ => trivial, fun n => ?_, ?_⟩⟩
  · exact (measure_union_le ..).trans_lt (by
      rw [h.outside, add_zero]; exact h.fin (c n) (e ▸ subset_iUnion K n))
  · rw [← iUnion_union, e, union_compl_self]

lemma LocalOn.le_of_compact (h : LocalOn U μ) (hU : IsOpen U)
    (hh : ∀ K : Set X, IsCompact K → K ⊆ U → μ K ≤ ν K) : μ ≤ ν := by
  have := h.sigmaFinite hU
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [← h.restrict_eq, Measure.restrict_apply hS,
    (hS.inter hU.measurableSet).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun c =>
    (hh K c (sub.trans inter_subset_right)).trans
      (measure_mono (sub.trans inter_subset_left))

lemma LocFin.open_approx (h : LocFin U μ) (hU : IsOpen U)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) {a : ℝ≥0∞} (ha : μ K < a) :
    ∃ V, K ⊆ V ∧ IsOpen V ∧ V ⊆ U ∧ μ V < a := by
  obtain ⟨L,c,s,t⟩ := exists_compact_between hK hU hKU
  have : IsFiniteMeasure (μ.restrict L) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h c t⟩
  obtain ⟨V,s',v,m⟩ := K.exists_isOpen_lt_of_lt _
    (show μ.restrict L K < _ from (Measure.restrict_le_self K).trans_lt ha)
  rw [Measure.restrict_apply v.measurableSet] at m
  exact ⟨V ∩ interior L, subset_inter s' s, v.inter isOpen_interior,
    inter_subset_right.trans (interior_subset.trans t),
    (measure_mono (inter_subset_inter_right _ interior_subset)).trans_lt m⟩

lemma LocFin.compact_approx (h : LocFin U μ) (hU : IsOpen U) {S : Set X}
    (mS : MeasurableSet S) (s : S ⊆ U) {a : ℝ≥0∞} (ha : a < μ S) :
    ∃ K ⊆ S, IsCompact K ∧ a < μ K := by
  have := (h.restrict hU.measurableSet).sigmaFinite hU
  have ha' : a < μ.restrict U S := by
    rwa [Measure.restrict_apply mS, inter_eq_self_of_subset_left s]
  rw [mS.measure_eq_iSup_isCompact] at ha'
  simp only [lt_iSup_iff] at ha'
  obtain ⟨K,s',c,hk⟩ := ha'
  exact ⟨K,s',c,hk.trans_le (Measure.restrict_le_self K)⟩

section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

lemma LocFin.integral_lower (h : LocFin U μ) (hf : NTest U f)
    {K : Set X} (hK : MeasurableSet K) (hl : ∀ x ∈ K, 1 ≤ f x) :
    μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
  classical
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable hf.toTestOn) (.of_forall hf.nonneg)]
  calc
    _ = ∫⁻ x, K.indicator (fun _ => 1) x ∂μ := by simp [lintegral_indicator hK]
    _ ≤ _ := lintegral_mono (fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hl x hx)
      · simp [hx])

omit [BorelSpace X] in
lemma NTest.integral_upper (hf : NTest U f) (hU : MeasurableSet U)
    (hb : ∀ x, f x ≤ 1) (μ : Measure X) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ U := by
  by_cases h : Integrable f μ
  swap
  · rw [integral_undef h, ENNReal.ofReal_zero]; exact bot_le
  rw [ofReal_integral_eq_lintegral_ofReal h (.of_forall hf.nonneg)]
  calc
    _ ≤ ∫⁻ x, U.indicator (fun _ => 1) x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases h : f x = 0
        · simp [h]
        · rw [indicator_of_mem (hf.mem h), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hb x)
    _ = _ := by simp [lintegral_indicator hU]
end

lemma LocalOn.le_of_test (hm : LocalOn U μ) (hn : LocFin U ν) (hU : IsOpen U)
    (test : ∀ f, NTest U f → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  refine hm.le_of_compact hU fun K c s => ?_
  by_contra! h
  obtain ⟨V,sub,v,t,m⟩ := hn.open_approx hU c s h
  obtain ⟨f,hf,b,l⟩ := NTest.cutoff v c sub
  exact m.not_ge ((hm.loc.integral_lower (hf.mono t) c.measurableSet
    (fun x hx => (l x hx).ge)).trans
    ((ENNReal.ofReal_le_ofReal (test _ (hf.mono t))).trans
      (hf.integral_upper v.measurableSet b ν)))

lemma LocalOn.ext (hm : LocalOn U μ) (hn : LocalOn U ν) (hU : IsOpen U)
    (test : ∀ f, NTest U f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν :=
  le_antisymm (hm.le_of_test hn.loc hU (fun f hf => (test f hf).le))
    (hn.le_of_test hm.loc hU (fun f hf => (test f hf).ge))

variable {ι : Type*} {l : Filter ι} {m : ι → Measure X}

/-- Vague convergence on an open set. -/
def Vague (U : Set X) (l : Filter ι) (m : ι → Measure X) (μ : Measure X) : Prop :=
  ∀ f, NTest U f → Tendsto (fun i => ∫ x, f x ∂(m i)) l (𝓝 (∫ x, f x ∂μ))

lemma Vague.eventually_lt (hm : Vague U l m μ) (hU : IsOpen U) (h : LocFin U μ)
    {V : Set X} (v : IsOpen V) (s : V ⊆ U) {a : ℝ≥0∞} (ha : a < μ V) :
    ∀ᶠ i in l, a < m i V := by
  obtain ⟨K,k,c,hk⟩ := h.compact_approx hU v.measurableSet s ha
  obtain ⟨f,hf,b,g⟩ := NTest.cutoff v c k
  filter_upwards [(ENNReal.tendsto_ofReal (hm f (hf.mono s))).eventually
    (lt_mem_nhds (hk.trans_le (h.integral_lower (hf.mono s) c.measurableSet
      (fun x hx => (g x hx).ge))))] with i hi
  exact lt_of_lt_of_le hi (hf.integral_upper v.measurableSet b _)

lemma Vague.eventually_gt_of (hm : Vague U l m μ) (hU : IsOpen U) (h : LocFin U μ)
    (fin : ∀ W ⊆ U, IsCompact W → ∀ᶠ i in l, m i W < ∞)
    {K : Set X} (c : IsCompact K) (s : K ⊆ U) {a : ℝ≥0∞} (ha : μ K < a) :
    ∀ᶠ i in l, m i K < a := by
  obtain ⟨V,k,v,t,hv⟩ := h.open_approx hU c s ha
  obtain ⟨f,hf,b,g⟩ := NTest.cutoff v c k
  filter_upwards [(ENNReal.tendsto_ofReal (hm f (hf.mono t))).eventually
    (gt_mem_nhds ((hf.integral_upper v.measurableSet b μ).trans_lt hv)),
    fin _ (hf.support.trans t) hf.compact] with i hi e
  have hl : LocFin (tsupport f) (m i) := fun _ _ sub => (measure_mono sub).trans_lt e
  have hf' : NTest (tsupport f) f := { hf with support := subset_rfl }
  exact (hl.integral_lower hf' c.measurableSet (fun x hx => (g x hx).ge)).trans_lt hi

lemma Vague.eventually_gt (hm : Vague U l m μ) (hU : IsOpen U) (h : LocFin U μ)
    (fin : ∀ i, LocFin U (m i))
    {K : Set X} (c : IsCompact K) (s : K ⊆ U) {a : ℝ≥0∞} (ha : μ K < a) :
    ∀ᶠ i in l, m i K < a :=
  hm.eventually_gt_of hU h (fun _ t k => Eventually.of_forall fun i => fin i k t) c s ha

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
