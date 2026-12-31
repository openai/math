module

public import OAI.NumberTheory.Langlands.Profile.Lower
public import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.GridProfile
import OAI.NumberTheory.Langlands.TimeGrid
import Mathlib.Topology.UrysohnsLemma

/-! Continuous minorants and majorants in L¹ with support control. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

open Function

variable [T2Space G] {K U : Set (TimeGroup G)}

theorem exists_bump (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U)
    (a : ℝ≥0) :
    ∃ f : Profile G, Continuous f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ≤ a) ∧ (∀ x ∈ K, f x = a) := by
  obtain ⟨V, hV, hK', hV'⟩ :=
    hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr h)
  obtain ⟨g, hg, hg', hc, hg01⟩ := exists_continuous_one_zero_of_isCompact hK hV.isClosed_compl
    (disjoint_compl_right.mono_left hK')
  let f : Profile G := ⟨g, .of_continuous g.continuous hc, fun x ↦ (hg01 x).1⟩
  refine ⟨a • f, continuous_const.mul g.continuous, ?_, ?_, ?_⟩
  · apply subset_trans (closure_mono _) hV'
    intro x hx
    by_contra hn
    apply hx
    rw [smul_apply, show f x = 0 from hg' hn, mul_zero]
  · exact fun x ↦ mul_le_of_le_one_right a.2 (hg01 x).2
  · intro x hx
    rw [smul_apply, show f x = 1 from hg hx, mul_one]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [T2Space G] in
theorem support_mono {f g : Profile G} (h : f ≤ g) : support f ⊆ support g :=
  fun x hx ↦ (lt_of_lt_of_le ((f.nonneg_apply x).lt_of_ne' hx) (h x)).ne'

variable [SecondCountableTopology G] {f : Profile G} {ε : ℝ}

theorem exists_continuous_minorant (hf : ∀ᵐ x ∂kappa G, LowerSemicontinuousAt f x) (hε : 0 < ε) :
    ∃ g : Profile G, Continuous g ∧ g ≤ f ∧ (∀ x ∈ tsupport g, g x < f x) ∧ dist g f < ε := by
  obtain ⟨D, hD, _⟩ := TimeGroup.exists_fine G
  obtain ⟨n, c, hle, hdist, h⟩ := (hD.profile_minorant hf hε).exists
  let E := D n
  choose q hq hs hqle hqeq using fun i ↦
    exists_bump (E.jordanSet_core i).isCompact_closure (E.isOpen_cell i)
      (E.closure_core_subset i) (c i)
  have hs' (i) : support (q i) ⊆ E.cell i := subset_closure.trans (hs i)
  let g := ∑ i, q i
  have hgs : tsupport g ⊆ ⋃ i, tsupport (q i) := by
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ ↦ isClosed_tsupport _)
    intro x hx
    by_contra he
    apply hx
    unfold g
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ by_contradiction fun hne ↦
      he (mem_iUnion.mpr ⟨i, subset_closure hne⟩)
  have hlt (x) (hx : x ∈ tsupport g) : g x < f x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hgs hx)
    have hne : c i ≠ 0 := by
      intro hz
      have : q i = 0 := le_antisymm (fun y ↦ by simpa [hz] using hqle i y) bot_le
      rw [this, coe_zero] at hi
      simp at hi
    have hm := hs i hi
    rw [show g x = q i x from sum_apply_of_mem q E.disjoint_cell hs' hm]
    exact (hqle _ _).trans_lt (h i hne x (subset_closure hm))
  have hgle : g ≤ f := by
    intro x
    by_cases hz : g x = 0
    · rw [hz]; exact f.nonneg_apply _
    · exact (hlt x (subset_closure hz)).le
  have hge : (D n).profile c ≤ g := by
    intro x
    by_cases hx : ∃ i, x ∈ E.core i
    · obtain ⟨i, hi⟩ := hx
      rw [JGrid.profile_apply_of_mem _ _ hi,
        show g x = q i x from sum_apply_of_mem q E.disjoint_cell hs' (E.core_subset i hi),
        hqeq i x (subset_closure hi)]
    · rw [JGrid.profile_apply_of_notMem _ _ (not_exists.mp hx)]
      exact g.nonneg_apply _
  refine ⟨g, ?_, hgle, hlt, ?_⟩
  · change Continuous (fun x ↦ (∑ i, q i) x)
    simp only [sum_apply]
    exact continuous_finsetSum _ (fun i _ ↦ hq i)
  · rw [dist_of_le hgle]
    rw [dist_of_le hle] at hdist
    exact (sub_le_sub_left (mass_le_mass hge) _).trans_lt hdist

theorem Jordan.exists_continuous_majorant (hf : f.Jordan)
    (hK : IsCompact K) (hfK : support f ⊆ K) (hU : IsOpen U) (h : K ⊆ U) (hε : 0 < ε) :
    ∃ g : Profile G, Continuous g ∧ f ≤ g ∧ tsupport g ⊆ U ∧
      (∀ x ∈ K, f x < g x) ∧ dist g f < ε := by
  obtain ⟨C, hC, hfC⟩ := f.isSignal.bdd_pos
  simp only [norm_apply] at hfC
  let a : ℝ≥0 := ⟨C+1, by positivity⟩
  obtain ⟨b, hb, hs, _, heq⟩ := exists_bump hK hU h a
  have hlt (x) (hx : x ∈ K) : f x < b x := by
    rw [heq x hx]
    exact (hfC x).trans_lt (lt_add_one _)
  have hle : f ≤ b := by
    intro x
    by_cases hx : f x = 0
    · rw [hx]; exact b.nonneg_apply _
    · exact (hlt x (hfK hx)).le
  have hc : (b - f).Jordan := (Jordan.of_continuous hb).sub hf
  obtain ⟨q, hq, hqle, hqlt, hd⟩ :=
    exists_continuous_minorant (hc.mono fun _ hx ↦ hx.lowerSemicontinuousAt) hε
  let g := b - q
  have hqb := hqle.trans tsub_le_self
  have hg (x) : g x = b x - q x := congrFun (coe_sub_of_le hqb) x
  have hfg : f ≤ g := by
    intro x
    rw [hg, le_sub_comm]
    exact (hqle x).trans_eq (congrFun (coe_sub_of_le hle) x)
  refine ⟨g, ?_, hfg, (closure_mono (support_mono tsub_le_self)).trans hs, ?_, ?_⟩
  · unfold g
    rw [coe_sub_of_le hqb]
    exact hb.sub hq
  · intro x hx
    rw [hg]
    by_cases h0 : q x = 0
    · simpa [h0] using hlt x hx
    rw [lt_sub_comm]
    exact (hqlt x (subset_closure h0)).trans_eq (congrFun (coe_sub_of_le hle) x)
  · rw [dist_comm, dist_of_le hfg, show g.mass = _ from mass_sub_of_le hqb, sub_right_comm]
    rwa [dist_of_le hqle, mass_sub_of_le hle] at hd

end Profile

end OAI.NumberTheory.Langlands
