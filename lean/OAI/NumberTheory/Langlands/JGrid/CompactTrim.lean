module

public import OAI.NumberTheory.Langlands.JordanSample

/-! Inner approximation of arbitrary profiles using compact trims. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace JGrid

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ ν : Measure X}

/-- Relabel the grid by an absolutely continuous measure. -/
abbrev relabel (D : JGrid μ) (h : ν ≪ μ) : JGrid ν where
  ι := D.ι
  cell := D.cell
  core := D.core
  nonempty_core := D.nonempty_core
  jordanSet_cell i := ⟨(D.jordanSet_cell i).measurableSet,
    (D.jordanSet_cell i).isCompact_closure, h (D.jordanSet_cell i).measure_frontier⟩
  jordanSet_core i := ⟨(D.jordanSet_core i).measurableSet,
    (D.jordanSet_core i).isCompact_closure, h (D.jordanSet_core i).measure_frontier⟩
  isOpen_cell := D.isOpen_cell
  isOpen_core := D.isOpen_core
  closure_core_subset := D.closure_core_subset
  disjoint_cell := D.disjoint_cell

theorem Fine.relabel {D : ℕ → JGrid μ} (hD : Fine D) (h : ν ≪ μ) :
    Fine (fun n ↦ (D n).relabel h) :=
  ⟨hD.shrink, h.ae_le hD.ae_cover⟩

end

open TimeGroup Function

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  [T2Space G]
  (D : JGrid (kappa G)) {K : Set (TimeGroup G)}

/-- Step on closed cores trimmed to a compact set. -/
def trimProfile (hK : IsCompact K) (c : D.ι → ℝ≥0) : Profile G :=
  ∑ i, Profile.strip (isClosed_closure.measurableSet.inter hK.measurableSet)
    ((D.jordanSet_core i).isCompact_closure.inter hK).closure (c i)

theorem mass_trimProfile (hK : IsCompact K) (c : D.ι → ℝ≥0) :
    (D.trimProfile hK c).mass =
      ∑ i, ((kappa G).restrict K).real (D.core i) * c i := by
  have h : (kappa G).restrict K ≪ kappa G := Measure.absolutelyContinuous_restrict
  rw [trimProfile, Profile.mass_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Profile.mass_strip, measureReal_def, measureReal_def,
    ← Measure.restrict_apply isClosed_closure.measurableSet,
    show ((kappa G).restrict K) (closure (D.core i)) = _ from
      ((D.relabel h).jordanSet_core i).measure_closure]

theorem trimProfile_le (hK : IsCompact K) (c : D.ι → ℝ≥0) {f : Profile G}
    (h : ∀ i, ∀ x ∈ closure (D.core i) ∩ K, c i ≤ f x) :
    D.trimProfile hK c ≤ f := by
  rw [trimProfile, Profile.sum_eq_sup (s := D.cell) _ D.disjoint_cell]
  · refine Finset.sup_le fun i _ x ↦ ?_
    rw [Profile.coe_strip]
    by_cases hx : x ∈ closure (D.core i) ∩ K
    · rw [indicator_of_mem hx]; exact h i x hx
    · rw [indicator_of_notMem hx]; exact f.nonneg_apply _
  · exact fun i ↦ (Profile.support_strip_subset ..).trans
      (inter_subset_left.trans (D.closure_core_subset i))

theorem Fine.trim_minorant [SecondCountableTopology G]
    {D : ℕ → JGrid (kappa G)} (hD : Fine D) {ι : Type*} [Finite ι] (f : ι → Profile G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∃ hK : IsCompact K, ∀ᶠ n in atTop, ∀ j, ∃ c : (D n).ι → ℝ≥0,
      (D n).trimProfile hK c ≤ f j ∧ dist ((D n).trimProfile hK c) (f j) < ε ∧
      ∀ i, c i ≠ 0 → ∀ x ∈ closure ((D n).cell i) ∩ K, c i < f j x := by
  obtain ⟨K, hK, _, hf, hd⟩ :=
    Profile.exists_compact_trim f (P := fun _ ↦ True) (by simp) (half_pos hε)
  refine ⟨K, hK, eventually_all.mpr fun j ↦ ?_⟩
  have h : (kappa G).restrict K ≪ kappa G := Measure.absolutelyContinuous_restrict
  let P (n) (i : (D n).ι) (c : ℝ≥0) := ∀ x ∈ closure ((D n).cell i) ∩ K, c < f j x
  have hP : ∀ᵐ x ∂(kappa G).restrict K, ∀ b : ℝ≥0, b < f j x → ∀ᶠ n in atTop,
      ∀ i, x ∈ (D n).core i → ∃ c, b < c ∧ P n i c := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx b hb
    obtain ⟨a, ha, ha'⟩ := exists_between hb
    have he : {y | y ∈ K → a < f j y} ∈ 𝓝 x :=
      eventually_nhdsWithin_iff.mp ((hf j x hx).eventually (lt_mem_nhds ha'))
    filter_upwards [hD.eventually_subset he] with n hn i hi
    exact ⟨⟨a, b.2.trans ha.le⟩, ha, fun y hy ↦ hn i hi hy.1 hy.2⟩
  filter_upwards [(hD.relabel h).lower_sum (f j).integrable.restrict P hP (half_pos hε)]
    with n hn
  obtain ⟨c, hc, hm⟩ := hn
  have hle : (D n).trimProfile hK c ≤ f j := by
    apply trimProfile_le
    intro i x hx
    by_cases hz : c i = 0
    · simp [hz]
    · exact (hc i hz x ⟨subset_closure ((D n).closure_core_subset i hx.1), hx.2⟩).le
  refine ⟨c, hle, ?_, hc⟩
  have hmass : ((f j).restrict hK.measurableSet).mass - ε / 2 < ((D n).trimProfile hK c).mass := by
    rw [mass_trimProfile, Profile.mass_restrict]
    exact hm
  have hrest : (f j).restrict hK.measurableSet ≤ f j := by
    intro x
    rw [Profile.coe_restrict]
    by_cases hx : x ∈ K <;> simp [hx]
  specialize hd j
  rw [Profile.dist_of_le hrest] at hd
  rw [Profile.dist_of_le hle]
  linarith

end JGrid

end OAI.NumberTheory.Langlands
