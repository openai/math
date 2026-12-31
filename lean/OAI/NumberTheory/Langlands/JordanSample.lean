module

public import OAI.NumberTheory.Langlands.GridProfile
import OAI.Probability.Langlands.JordanApproximation
import OAI.MeasureTheory.Langlands.CompactLusin
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Sampling arbitrary profiles on fine grids. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

open TimeGroup Function

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  [T2Space G] {ι : Type*}

namespace Profile

open MeasureTheory.Langlands

theorem exists_compact_trim [SecondCountableTopology G] [Finite ι]
    (f : ι → Profile G) {P : TimeGroup G → Prop} (hP : ∀ᵐ x ∂kappa G, P x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∃ hK : IsCompact K, (∀ x ∈ K, P x) ∧ (∀ i, ContinuousOn (f i) K) ∧
      ∀ i, dist ((f i).restrict hK.measurableSet) (f i) < ε := by
  let S := ⋃ i, tsupport (f i)
  have hS : IsCompact S := isCompact_iUnion fun i ↦ (f i).hasCompactSupport
  obtain ⟨t, ht, hm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  obtain ⟨δ, hδ, hδ'⟩ := ENNReal.exists_pos_sum_of_countable (ε := ∞) (by simp) ℕ
  choose K hK hc hμ hf using fun n ↦ lusin_compact (μ := kappa G) (hS.measurableSet.diff hm)
    (ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) hS.measure_lt_top))
    (Measurable.of_eval (f := fun x i ↦ f i x) (fun i ↦ (f i).measurable))
    (ENNReal.coe_pos.mpr (hδ n)).ne'
  have hev := ae_eventually_notMem ((ENNReal.tsum_le_tsum (fun n ↦ (hμ n).le)).trans_lt hδ').ne
  have ht' : ∀ᵐ x ∂kappa G, x ∉ t := by simpa [ae_iff] using ht0
  have hlim (i : ι) : Tendsto (fun n ↦ (f i).restrict (hc n).measurableSet) atTop (𝓝 (f i)) := by
    apply tendsto_of_dominated (f i)
    · filter_upwards [hev, ht'] with x hx hx'
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      rw [coe_restrict]
      by_cases h : x ∈ K n
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact by_contradiction fun he ↦ hn ⟨⟨mem_iUnion.mpr ⟨i, subset_closure he⟩, hx'⟩, h⟩
    · refine Eventually.of_forall fun n x ↦ ?_
      rw [coe_restrict]
      by_cases h : x ∈ K n <;> simp [h]
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hlim i) ε hε).exists
  exact ⟨_, hc n, fun x hx ↦ by_contradiction fun he ↦ (hK n hx).2 (ht he),
    continuousOn_pi.mp (hf n), hn⟩

end Profile

namespace JGrid.Fine

open Probability.Langlands

variable {D : ℕ → JGrid (kappa G)}

theorem tendsto_sample (hD : Fine D) {K : Set (TimeGroup G)} (hK : IsCompact K)
    {f : Profile G} (hf : ContinuousOn f K)
    (c : (n : ℕ) → (D n).ι → ℝ≥0)
    (hc : ∀ n i, (∃ x ∈ (D n).core i ∩ K, c n i = f x) ∨
      (¬ ((D n).core i ∩ K).Nonempty ∧ c n i = 0)) :
    Tendsto (fun n ↦ (D n).profile (c n)) atTop (𝓝 (f.restrict hK.measurableSet)) := by
  obtain ⟨U, hU, hj, hKU, _⟩ := exists_isOpen_jordanSet (kappa G) hK isOpen_univ (subset_univ _)
  obtain ⟨C, hC, h⟩ := f.isSignal.bdd_pos
  simp only [Profile.norm_apply] at h
  apply Profile.tendsto_of_dominated
    (Profile.strip hj.measurableSet hj.isCompact_closure ⟨C, hC.le⟩)
  · filter_upwards [hD.ae_cover] with x hx
    rw [Profile.coe_restrict]
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
      intro V hV
      have hev : {y | y ∈ K → f y ∈ V} ∈ 𝓝 x :=
        eventually_nhdsWithin_iff.mp ((hf x h).eventually (show ∀ᶠ z in 𝓝 (f x), z ∈ V from hV))
      change ∀ᶠ n in atTop, (D n).profile (c n) x ∈ V
      filter_upwards [hx, hD.eventually_subset hev] with n hn hsub
      obtain ⟨i, hi⟩ := hn
      rw [profile_apply_of_mem _ _ hi]
      obtain ⟨y, ⟨hy, hy'⟩, he⟩ := (hc n i).resolve_right (fun he ↦ he.1 ⟨x, hi, h⟩)
      rw [he]
      exact hsub i hi (subset_closure ((D n).core_subset _ hy)) hy'
    · rw [indicator_of_notMem h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hx, hD.eventually_subset (hK.isClosed.isOpen_compl.mem_nhds h)] with n hn hsub
      obtain ⟨i, hi⟩ := hn
      rw [profile_apply_of_mem _ _ hi]
      rcases hc n i with ⟨y, ⟨hy, hy'⟩, _⟩ | he
      · exact (hsub i hi (subset_closure ((D n).core_subset _ hy)) hy').elim
      · rw [he.2, NNReal.coe_zero]
  · filter_upwards [hD.eventually_subset_isCompact hK
      (fun x hx ↦ hU.mem_nhds (hKU hx))] with n hn x
    by_cases hx : ∃ i, x ∈ (D n).core i
    · obtain ⟨i, hi⟩ := hx
      rw [profile_apply_of_mem _ _ hi]
      rcases hc n i with ⟨y, ⟨hy, hy'⟩, he⟩ | he
      · have hu := hn i ⟨y, subset_closure ((D n).core_subset _ hy), hy'⟩
          (subset_closure ((D n).core_subset _ hi))
        erw [he, Profile.coe_strip, indicator_of_mem hu]
        exact h _
      · rw [he.2, NNReal.coe_zero]
        exact Profile.nonneg_apply _ _
    · rw [profile_apply_of_notMem _ _ (not_exists.mp hx)]
      exact Profile.nonneg_apply _ _

theorem sample [SecondCountableTopology G] [Finite ι]
    (hD : Fine D) (f : ι → Profile G) {P : TimeGroup G → Prop} (hP : ∀ᵐ x ∂kappa G, P x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c : ι → (D n).ι → ℝ≥0,
      (∀ i, (∀ j, c j i = 0) ∨ ∃ x ∈ (D n).core i, P x ∧ ∀ j, c j i = f j x) ∧
      (∀ j, dist ((D n).profile (c j)) (f j) < ε) := by
  classical
  obtain ⟨K, hK, hP, hf, h⟩ := Profile.exists_compact_trim f hP (half_pos hε)
  have hm (n) (i : (D n).ι) : ∃ c : ι → ℝ≥0,
      (∃ x ∈ (D n).core i ∩ K, ∀ j, c j = f j x) ∨
      (¬ ((D n).core i ∩ K).Nonempty ∧ ∀ j, c j = 0) := by
    by_cases hx : ((D n).core i ∩ K).Nonempty
    · obtain ⟨x, hx⟩ := hx
      exact ⟨fun j ↦ ⟨_, (f j).nonneg_apply x⟩, .inl ⟨x, hx, fun _ ↦ rfl⟩⟩
    · exact ⟨fun _ ↦ 0, .inr ⟨hx, fun _ ↦ rfl⟩⟩
  choose c hc using hm
  have hd (j) : ∀ᶠ n in atTop, dist ((D n).profile (fun i ↦ c n i j)) (f j) < ε := by
    have ht := hD.tendsto_sample hK (hf j) (fun n i ↦ c n i j)
      (fun n i ↦ (hc n i).imp
        (by rintro ⟨x, hx, he⟩; exact ⟨x, hx, he j⟩)
        (fun h ↦ ⟨h.1, h.2 j⟩))
    filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn
    rw [← add_halves ε]
    exact (dist_triangle ..).trans_lt (add_lt_add hn (h j))
  filter_upwards [eventually_all.mpr hd] with n hn
  refine ⟨fun j i ↦ c n i j, fun i ↦ ?_, hn⟩
  rcases hc n i with ⟨x, ⟨hi, hx⟩, he⟩ | h
  · exact .inr ⟨x, hi, hP x hx, he⟩
  · exact .inl h.2

theorem sample_one [SecondCountableTopology G]
    (hD : Fine D) (f : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c : (D n).ι → ℝ≥0,
      (∀ i, c i = 0 ∨ ∃ x ∈ (D n).core i, c i = f x) ∧
      dist ((D n).profile c) f < ε := by
  filter_upwards [hD.sample (fun _ : Unit ↦ f) (P := fun _ ↦ True)
    (.of_forall fun _ ↦ trivial) hε] with n hn
  obtain ⟨c, hc, hd⟩ := hn
  refine ⟨c (), fun i ↦ ?_, hd ()⟩
  rcases hc i with h | ⟨x, hx, _, he⟩
  · exact .inl (h ())
  · exact .inr ⟨_, hx, he ()⟩

end JGrid.Fine

end OAI.NumberTheory.Langlands
