module

public import OAI.NumberTheory.Langlands.Meter.Cell
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Reading label observables by separating ordered pairs

A lattice version of the measurable Stone-Weierstrass principle, on Radon
finite measure spaces. In particular, to read a continuous real observable
on a compact group it suffices to read its *upper* threshold events and all
their left translates. (A sublattice need not read complements.)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Meter
open Set Filter Topology MeasureTheory


/-- Compactness bootstrap for separating ordered pairs by a lattice. -/
theorem separate_compacts {X : Type*} [TopologicalSpace X]
    {P : Set X → Prop} (he : P ∅) (hu : P univ)
    (hcup : ∀ {A B}, P A → P B → P (A ∪ B))
    (hcap : ∀ {A B}, P A → P B → P (A ∩ B))
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ x ∈ K, ∀ y ∈ L, ∃ A, P A ∧ A ∈ 𝓝 x ∧ Aᶜ ∈ 𝓝 y) :
    ∃ A, P A ∧ K ⊆ A ∧ L ⊆ Aᶜ := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, he, Subset.rfl, by simp⟩
  · rintro _ _ hk ⟨A, hA, hx, hy⟩
    exact ⟨A, hA, hk.trans hx, hy⟩
  · rintro _ _ ⟨A, hA, hx, hy⟩ ⟨B, hB, hx', hy'⟩
    refine ⟨_, hcup hA hB, union_subset_union hx hx', ?_⟩
    rw [compl_union]
    exact subset_inter hy hy'
  intro x hx
  suffices ∃ A, P A ∧ A ∈ 𝓝 x ∧ L ⊆ Aᶜ from
    let ⟨A,hA,hx',hy⟩ := this
    ⟨A, mem_nhdsWithin_of_mem_nhds hx', A, hA, Subset.rfl, hy⟩
  refine hL.induction_on ?_ ?_ ?_ ?_
  · exact ⟨univ, hu, univ_mem, empty_subset _⟩

  · rintro _ _ hk ⟨A, hA, hx, hy⟩
    exact ⟨A, hA, hx, hk.trans hy⟩
  · rintro _ _ ⟨A, hA, hx, hy⟩ ⟨B, hB, hx', hy'⟩
    refine ⟨_, hcap hA hB, inter_mem hx hx', ?_⟩
    rw [compl_inter]
    exact union_subset_union hy hy'
  intro y hy
  obtain ⟨A, hA, hx', hy'⟩ := hs x hx y hy
  exact ⟨Aᶜ, mem_nhdsWithin_of_mem_nhds hy', A, hA, hx', Subset.rfl⟩

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  [MetricSpace α] [RankMetric α]

theorem cell_of_separates {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    (m : Meter α X) [m.measure.InnerRegularCompactLTTop]
    (P : α → Prop) (hc : IsClosed {x | P x}) (hb : P ⊥) (ht : P ⊤)
    (hsup : ∀ {x y}, P x → P y → P (x ⊔ y))
    (hinf : ∀ {x y}, P x → P y → P (x ⊓ y))
    {f : X → Y} (hf : Measurable f)
    (hs : ∀ x y, f x ≠ f y →
      ∃ A, MeasurableSet A ∧ P (m.cell A) ∧ A ∈ 𝓝 x ∧ Aᶜ ∈ 𝓝 y) :
    ∀ D, P ((m.map f hf).cell D) := by
  intro D
  by_cases hD : MeasurableSet D
  swap
  · rwa [cell_not_meas _ hD]
  rw [cell_map _ hD]
  change m.cell _ ∈ {x | P x}
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have inner (E) (hE : MeasurableSet E) :
      ∃ K ⊆ E, IsCompact K ∧ m.measure.real (E \ K) < ε / 2 := by
    obtain ⟨K, hK, h, h'⟩ := hE.exists_isCompact_sdiff_lt
      (measure_ne_top m.measure _) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    exact ⟨K, hK, h, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp h'⟩
  obtain ⟨K, hk, hK, hk'⟩ := inner _ (hf hD)
  obtain ⟨L, hl, hL, hl'⟩ := inner _ (hf hD).compl
  obtain ⟨A, ⟨hA, h⟩, hx, hy⟩ := separate_compacts (P := fun A ↦ MeasurableSet A ∧ P (m.cell A))
    ⟨.empty, by rwa [cell_empty]⟩ ⟨.univ, by rwa [cell_univ]⟩
    (fun ha hb ↦ ⟨ha.1.union hb.1, by rw [cell_union _ ha.1 hb.1]; exact hsup ha.2 hb.2⟩)
    (fun ha hb ↦ ⟨ha.1.inter hb.1, by rw [cell_inter _ ha.1 hb.1]; exact hinf ha.2 hb.2⟩) hK hL
    (fun x hx y hy ↦
      let ⟨A, hA, h, h'⟩ := hs x y (fun he ↦ hl hy (show f y ∈ D from he ▸ hk hx))
      ⟨A, ⟨hA,h⟩, h'⟩)

  refine ⟨_, h, ?_⟩
  rw [dist_eq_rdist, rdist, gap_cell _ (hf hD) hA, gap_cell _ hA (hf hD)]
  apply (add_lt_add (_root_.lt_of_le_of_lt _ hk') (_root_.lt_of_le_of_lt _ hl')).trans_le (add_halves ε).le
  · exact measureReal_mono (sdiff_subset_sdiff_right hx)
  · exact measureReal_mono (fun _ h ↦ ⟨h.2, fun hl ↦ hy hl h.1⟩)


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem translate_separates {f : G → ℝ} (hf : Continuous f)
    {a x y} (h : f (a * x) ≠ f (a * y)) :
    ∃ b, f (b * y) < f (b * x) := by
  by_contra! hn
  apply h
  apply (hn a).antisymm
  have hstep (g : G) : f g ≤ f (g * (x⁻¹ * y)) := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hn (g * x⁻¹)
  have hcl : IsClosed {z : G | f (a * y) ≤ f (a * y * z)} :=
    isClosed_le continuous_const (by fun_prop)
  have hp : f (a * y) ≤ f (a * y * (x⁻¹ * y) ^ (-1 : ℤ)) := by
    refine hcl.mem_of_mapClusterPt (mapClusterPt_self_zpow_atTop_pow _ _)
      (Eventually.of_forall fun n ↦ ?_)
    change f (a * y) ≤ f (a * y * (x⁻¹ * y) ^ n)
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact ih.trans (hstep _)
  simpa only [zpow_neg, zpow_one, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hp

theorem cell_of_upper_translates [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (m : Meter α G) [m.measure.InnerRegularCompactLTTop]
    (P : α → Prop) (hc : IsClosed {x | P x}) (hb : P ⊥) (ht : P ⊤)

    (hsup : ∀ {x y}, P x → P y → P (x ⊔ y))
    (hinf : ∀ {x y}, P x → P y → P (x ⊓ y))
    {f : G → ℝ} (hf : Continuous f)
    (hs : ∀ b t, P (m.cell {g | t < f (b * g)}))
    (a : G) (D : Set ℝ) :
    P ((m.map (fun g ↦ f (a * g)) (hf.comp (continuous_const.mul continuous_id)).measurable).cell D) := by
  refine cell_of_separates m P hc hb ht hsup hinf _ ?_ D
  intro x y h
  obtain ⟨b, hb⟩ := translate_separates hf h
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  have c : Continuous fun g ↦ f (b * g) := by fun_prop
  exact ⟨_, (isOpen_lt continuous_const c).measurableSet, hs b t,
    (isOpen_lt continuous_const c).mem_nhds ht',
    mem_of_superset ((isOpen_lt c continuous_const).mem_nhds ht)
      (fun z h ↦ (show f (b * z) < t from h).not_gt)⟩

end OAI.NumberTheory.Langlands.Meter
