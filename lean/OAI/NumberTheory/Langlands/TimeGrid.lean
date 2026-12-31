module

public import OAI.NumberTheory.Langlands.JordanTime
public import OAI.NumberTheory.Langlands.Fine
import Mathlib.Order.Interval.Set.Union

/-! Fine grids of elementary open rectangles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

open TimeGroup Multiplicative

theorem JPartition.exists_Ioc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ D : JPartition volume (Ioc a b), ∀ i, ∃ l r, D.cell i = Ioc l r ∧ r - l ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let f (n : ℕ) := min (a + n * δ) b
  have hf : Monotone f := fun _ _ h ↦ min_le_min
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hδ.le)) le_rfl
  have hf0 : f 0 = a := by simpa [f]
  have hfN : f N = b := min_eq_right (by linarith [(div_lt_iff₀ hδ).mp hN])
  let D : JPartition volume (Ioc a b) := {
    ι := Fin N
    cell i := Ioc (f i) (f (i.val + 1))
    jordanSet_cell _ := jordanSet_Ioc
    disjoint_cell := by
      intro i j h
      apply disjoint_left.mpr
      intro x hi hj
      rcases lt_or_gt_of_ne h with hij|hji
      · exact (hj.1.trans_le hi.2).not_ge (hf hij)
      · exact (hi.1.trans_le hj.2).not_ge (hf hji)
    iUnion_cell := by
      rw [← hf0, ← hfN]
      apply subset_antisymm (iUnion_subset fun i ↦
        Ioc_subset_Ioc (hf (Nat.zero_le _)) (hf i.isLt))
      intro x hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N f hx)
      exact mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, hx⟩ }

  refine ⟨D, fun i ↦ ⟨_, _, rfl, sub_le_iff_le_add.mpr ?_⟩⟩
  unfold f
  rw [add_min]
  apply min_le_min
  · push_cast; linarith
  · exact le_add_of_nonneg_left hδ.le

theorem exists_Ioo_between {K : Set ℝ} {a b : ℝ} (hK : IsCompact K) (h : K ⊆ Ioo a b) :
    ∃ l r, K ⊆ Ioo l r ∧ closure (Ioo l r) ⊆ Ioo a b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, by simp⟩
  obtain ⟨x, hx⟩ := hK.exists_isLeast hne
  obtain ⟨y, hy⟩ := hK.exists_isGreatest hne
  obtain ⟨l, hal, hl⟩ := exists_between (h hx.1).1
  obtain ⟨r, hr, hrb⟩ := exists_between (h hy.1).2
  refine ⟨l, r, fun z hz ↦ ⟨hl.trans_le (hx.2 hz), (hy.2 hz).trans_lt hr⟩, ?_⟩
  exact (closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans (fun z hz ↦
    ⟨hal.trans_le hz.1, hz.2.trans_lt hrb⟩)

private theorem exists_interval_grid {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : U ∈ 𝓝 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ D : JGrid (volume : Measure ℝ), volume (Ioc a b \ ⋃ i, D.core i) < ε ∧
      (∀ i, (∃ l r, D.cell i = Ioo l r) ∧ ∃ l r, D.core i = Ioo l r) ∧
      ∀ i, ∀ x ∈ closure (D.cell i), ∀ y ∈ closure (D.cell i), x - y ∈ U := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨D, hD⟩ := JPartition.exists_Ioc hab (half_pos hδ)
  obtain ⟨E, hE, hshape⟩ := D.trim (fun _ u ↦ ∃ l r, u = Ioo l r) (fun i K hK h ↦ by
    obtain ⟨l, r, hi, _⟩ := hD i
    rw [hi, interior_Ioc] at h ⊢
    obtain ⟨_, _, h₁, h₂⟩ := exists_Ioo_between hK h
    exact ⟨_, isOpen_Ioo, jordanSet_Ioo, h₁, h₂, _, _, rfl⟩) hε
  refine ⟨E, hE, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, he, hc⟩ := hshape i
    obtain ⟨l, r, hj, _⟩ := hD j
    rw [he, hj, interior_Ioc]
    exact ⟨⟨_, _, rfl⟩, hc⟩
  · obtain ⟨j, he, _⟩ := hshape i
    obtain ⟨l, r, hj, hδ'⟩ := hD j
    rw [he, hj, interior_Ioc]
    intro x hx y hy
    have hx := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx
    have hy := closure_minimal Ioo_subset_Icc_self isClosed_Icc hy
    apply h
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor
    · linarith [hx.1, hy.2]
    · linarith [hx.2, hy.1]

open JGrid

theorem exists_fine_interval :
    ∃ D : ℕ → JGrid (volume : Measure (Multiplicative ℝ)), Fine D ∧ RightSmall D ∧
      ∀ n i, (∃ l r, (D n).cell i = toAdd ⁻¹' Ioo l r) ∧
        (∃ l r, (D n).core i = toAdd ⁻¹' Ioo l r) := by
  refine exists_fine_rightSmall_of_trim (fun n ↦ toAdd ⁻¹' Ioc (-(n : ℝ)) n) ?_
    (fun D ↦ ∀ i, (∃ l r, D.cell i = toAdd ⁻¹' Ioo l r) ∧ ∃ l r, D.core i = toAdd ⁻¹' Ioo l r) ?_
  · intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x.toAdd|)] with n hn
    exact ⟨(abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩
  · intro n U hU ε hε
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    exact exists_interval_grid ((neg_nonpos.mpr hn).trans hn) hU hε

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace TimeGroup

open MeasureTheory.Langlands Probability.Langlands

variable [T2Space G]

theorem exists_isOpenRect_mem {x : TimeGroup G} {s : Set (TimeGroup G)} (hs : s ∈ 𝓝 x) :
    ∃ u, IsOpenRect u ∧ x ∈ u ∧ closure u ⊆ s := by
  obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨t, ht, hj, hx, hc⟩ := exists_isOpen_jordanSet_mem (haarProb G) hv
  change (u : Set ℝ) ∈ 𝓝 x.1.toAdd at hu
  obtain ⟨l, r, h₁, h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨a, b, h₁, h₃⟩ := exists_Ioo_between isCompact_singleton (singleton_subset_iff.mpr h₁)
  refine ⟨_, ⟨a, b, t, ht, hj, rfl⟩, ⟨h₁ rfl, hx⟩, ?_⟩
  rw [closure_prod_eq]
  exact subset_trans (prod_mono (show closure (toAdd ⁻¹' Ioo a b) ⊆ u from h₃.trans h₂) hc) h

variable (G) in
/-- Fine sequence of grids of elementary open rectangles. -/
theorem exists_fine [SecondCountableTopology G] :
    ∃ D : ℕ → JGrid (kappa G), Fine D ∧ RightSmall D ∧
      ∀ n i, IsOpenRect ((D n).cell i) ∧ IsOpenRect ((D n).core i) := by
  obtain ⟨D, hd, hd', hd''⟩ := exists_fine_interval
  obtain ⟨E, he, he'⟩ := exists_fine_rightSmall_compact (haarProb G)
  refine ⟨_, hd.prod he, hd'.prod he', ?_⟩
  rintro n ⟨i, j⟩
  change IsOpenRect ((D n).cell i ×ˢ (E n).cell j) ∧ IsOpenRect ((D n).core i ×ˢ (E n).core j)
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := hd'' n i
  rw [h₁, h₂]
  exact ⟨⟨_, _, _, (E n).isOpen_cell _, (E n).jordanSet_cell _, rfl⟩,
    ⟨_, _, _, (E n).isOpen_core _, (E n).jordanSet_core _, rfl⟩⟩

end TimeGroup

end OAI.NumberTheory.Langlands
