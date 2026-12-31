module

public import OAI.NumberTheory.Langlands.JordanSet.Set

/-!
# Jordan grids

Two-tier cells. The `core` sits with margin inside a larger `cell`. The latter sets are still
disjoint. `Fine` if along a sequence we have local shrinkage and a.e. eventual coverage by
cores. Product grids inherit this.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- Finite family of nonempty disjoint open Jordan cells with cores. -/
structure JGrid (μ : Measure X) where
  ι : Type
  [fintype : Fintype ι]
  cell : ι → Set X
  core : ι → Set X
  nonempty_core : ∀ i, (core i).Nonempty
  jordanSet_cell : ∀ i, JordanSet μ (cell i)
  jordanSet_core : ∀ i, JordanSet μ (core i)
  isOpen_cell : ∀ i, IsOpen (cell i)
  isOpen_core : ∀ i, IsOpen (core i)
  closure_core_subset : ∀ i, closure (core i) ⊆ cell i
  disjoint_cell : Pairwise fun i j ↦ Disjoint (cell i) (cell j)

attribute [instance] JGrid.fintype

namespace JGrid

variable {μ : Measure X} {ν : Measure Y}

section Basic

variable (D : JGrid μ)

theorem core_subset (i) : D.core i ⊆ D.cell i :=
  subset_closure.trans (D.closure_core_subset i)

theorem nonempty_cell (i) : (D.cell i).Nonempty :=
  (D.nonempty_core i).mono (D.core_subset i)

theorem disjoint_core : Pairwise fun i j ↦ Disjoint (D.core i) (D.core j) :=
  fun _ _ h ↦ (D.disjoint_cell h).mono (D.core_subset _) (D.core_subset _)

/-- Grid on product. -/
abbrev prod [SFinite ν] (E : JGrid ν) : JGrid (μ.prod ν) where
  ι := D.ι × E.ι
  core i := D.core i.1 ×ˢ E.core i.2
  cell i := D.cell i.1 ×ˢ E.cell i.2
  nonempty_core i := (D.nonempty_core _).prod (E.nonempty_core _)
  jordanSet_core i := (D.jordanSet_core _).prod (E.jordanSet_core _)
  jordanSet_cell i := (D.jordanSet_cell _).prod (E.jordanSet_cell _)
  isOpen_cell i := (D.isOpen_cell _).prod (E.isOpen_cell _)
  isOpen_core i := (D.isOpen_core _).prod (E.isOpen_core _)
  closure_core_subset i := by
    rw [closure_prod_eq]
    exact prod_mono (D.closure_core_subset _) (E.closure_core_subset _)
  disjoint_cell := by
    intro i j hne
    apply disjoint_left.mpr
    intro z hi hj
    apply hne
    apply Prod.ext
    · exact by_contradiction fun h ↦ disjoint_left.mp (D.disjoint_cell h) hi.1 hj.1
    · exact by_contradiction fun h ↦ disjoint_left.mp (E.disjoint_cell h) hi.2 hj.2

/-- Subgrid indexed by a finite set. -/
abbrev restrict (s : Finset D.ι) : JGrid μ where
  ι := s
  core i := D.core i
  cell i := D.cell i
  nonempty_core i := D.nonempty_core i
  jordanSet_core i := D.jordanSet_core i
  jordanSet_cell i := D.jordanSet_cell i
  isOpen_core i := D.isOpen_core i
  isOpen_cell i := D.isOpen_cell i
  closure_core_subset i := D.closure_core_subset i
  disjoint_cell := fun _ _ h ↦ D.disjoint_cell (fun he ↦ h (Subtype.ext he))

end Basic

/-- Asymptotic fineness, without fixing a compact region. -/
structure Fine (D : ℕ → JGrid μ) : Prop where
  shrink (x : X) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ i, (closure ((D n).cell i) ∩ t).Nonempty →
      closure ((D n).cell i) ⊆ s
  ae_cover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∃ i, x ∈ (D n).core i

namespace Fine

variable {D : ℕ → JGrid μ} {E : ℕ → JGrid ν}

theorem prod [SFinite ν] (hD : Fine D) (hE : Fine E) :
    Fine (fun n ↦ (D n).prod (E n)) where
  shrink := by
    rintro ⟨x, y⟩ s hs
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hs
    obtain ⟨t, ht, ht'⟩ := hD.shrink x hu
    obtain ⟨t', hs', ht''⟩ := hE.shrink y hv
    refine ⟨t ×ˢ t', mem_nhds_prod_iff.mpr ⟨_, ht, _, hs', subset_rfl⟩, ?_⟩
    filter_upwards [ht', ht''] with n h h' i
    rw [closure_prod_eq]
    rintro ⟨z, ⟨hz, hz'⟩, ht, ht'⟩
    exact (prod_mono (h _ ⟨_, hz, ht⟩) (h' _ ⟨_, hz', ht'⟩)).trans huv
  ae_cover := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hD.ae_cover,
      Measure.quasiMeasurePreserving_snd.ae hE.ae_cover] with x hx hx'
    filter_upwards [hx, hx'] with n h h'
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    exact ⟨(i, j), hi, hj⟩

theorem eventually_subset (hD : Fine D) {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∀ i, x ∈ (D n).core i → closure ((D n).cell i) ⊆ s := by
  obtain ⟨t, ht, h⟩ := hD.shrink x hs
  filter_upwards [h] with n hn i hi
  exact hn i ⟨x, subset_closure ((D n).core_subset i hi), mem_of_mem_nhds ht⟩

theorem eventually_isCompact (hD : Fine D) {K : Set X} (hK : IsCompact K)
    (P : Set X → Prop) (h : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ t ⊆ s, P t) :
    ∀ᶠ n in atTop, ∀ i, (closure ((D n).cell i) ∩ K).Nonempty →
      P (closure ((D n).cell i)) := by
  refine hK.induction_on (p := fun L ↦ ∀ᶠ n in atTop, ∀ i, (closure ((D n).cell i) ∩ L).Nonempty →
    P (closure ((D n).cell i))) ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ht
    filter_upwards [ht] with n hn i hi
    exact hn i (hi.mono (inter_subset_inter_right _ hst))
  · intro s t hs ht
    filter_upwards [hs, ht] with n hn hn' i hi
    rw [inter_union_distrib_left, union_nonempty] at hi
    exact hi.elim (hn i) (hn' i)
  · intro x hx
    obtain ⟨s, hs, hP⟩ := h x hx
    obtain ⟨t, ht, h⟩ := hD.shrink x hs
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
    filter_upwards [h] with n hn i hi
    exact hP _ (hn i hi)

theorem eventually_subset_isCompact (hD : Fine D) {K s : Set X} (hK : IsCompact K)
    (hs : ∀ x ∈ K, s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∀ i, (closure ((D n).cell i) ∩ K).Nonempty →
      closure ((D n).cell i) ⊆ s :=
  hD.eventually_isCompact hK (· ⊆ s) fun x hx ↦ ⟨s, hs x hx, fun _ h ↦ h⟩

end Fine

end JGrid

end OAI.NumberTheory.Langlands
