module

public import OAI.NumberTheory.Langlands.Meter.Cell
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-! # Extension from an algebra -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

/-!
## Label extension by isometry
-/

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S : Type*} [MeasurableSpace S]
open Filter MeasurableSpace
open scoped RankMetric symmDiff

/-- Isometrically representing events (with their symmetric difference
distance), with prescribed bottom and top, forces the label structure. -/
theorem exists_of_rdist (μ : Measure S) [IsFiniteMeasure μ] (c : Set S → α)
    (h₀ : c ∅ = ⊥) (h₁ : c univ = ⊤)
    (hd : ∀ s t, MeasurableSet s → MeasurableSet t → rdist (c s) (c t) = μ.real (s ∆ t)) :
    ∃ m : Meter α S, m.measure = μ ∧ ∀ s, MeasurableSet s → m.cell s = c s := by
  have hr {s} (hs : MeasurableSet s) : rk (c s) - rk (⊥ : α) = μ.real s := by
    simpa [h₀, rdist_of_le bot_le, symmDiff] using hd ∅ s MeasurableSet.empty hs
  have h {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      rk (c (s ∩ t)) = rk (c s ⊓ c t) ∧ rk (c (s ∪ t)) = rk (c s ⊔ c t) := by
    have e := hd s t hs ht
    rw [rdist_eq, symmDiff_eq_sup_sdiff_inf] at e
    change _ = μ.real ((s ∪ t) \ (s ∩ t)) at e
    rw [measureReal_sdiff (inter_subset_left.trans subset_union_left) (hs.inter ht)] at e
    constructor <;>
      linarith only [e, hr hs, hr ht, hr (hs.inter ht), hr (hs.union ht),
        rk_sup_add_rk_inf (c s) (c t), measureReal_union_add_inter (μ := μ) (s := s) ht]
  have mono {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (hle : s ⊆ t) :
      c s ≤ c t := by
    have e := (h hs ht).1
    rw [inter_eq_self_of_subset_left hle] at e
    exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left e.le)
  refine ⟨ofCell c μ h₀ h₁ ?_ ?_ ?_, rfl, fun _ hs ↦ cell_ofCell hs⟩
  · exact fun hs ht ↦ eq_of_le_of_rk_ge (le_inf (mono (hs.inter ht) hs inter_subset_left)
      (mono (hs.inter ht) ht inter_subset_right)) (h hs ht).1.ge
  · exact fun hs ht ↦ (eq_of_le_of_rk_ge (sup_le (mono hs (hs.union ht) subset_union_left)
      (mono ht (hs.union ht) subset_union_right)) (h hs ht).2.le).symm
  · intro s hs
    rw [hr hs, ofReal_measureReal]

private theorem extend_isometry {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] {D : Set X} (hd : Dense D) {f : D → Y} (hf : Isometry f) :
    Isometry (hd.extend f) := by
  have hc := (hd.uniformContinuous_extend hf.uniformContinuous).continuous
  have eq : IsClosed {p : X × X |
      dist (hd.extend f p.1) (hd.extend f p.2) = dist p.1 p.2} :=
    isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  refine isometry_iff_dist_eq.mpr fun x y ↦ closure_minimal ?_ eq (hd.prod hd (x,y))
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  let u : D := ⟨s,hs⟩
  let v : D := ⟨t,ht⟩
  change dist (hd.extend f u) (hd.extend f v) = dist u v
  rw [hd.extend_eq hf.continuous, hd.extend_eq hf.continuous, hf.dist_eq]

variable [RankCC α]

/-- Extend cells given on a generating algebra with a prescribed measure. -/
theorem exists_of_dense (μ : Measure S) [IsFiniteMeasure μ] {C : Set (Set S)}
    (hC : IsSetAlgebra C) (hgen : generateFrom C = ‹MeasurableSpace S›)
    (c : Set S → α) (h₀ : c ∅ = ⊥) (h₁ : c univ = ⊤)
    (hd : ∀ s ∈ C, ∀ t ∈ C, rdist (c s) (c t) = μ.real (s ∆ t)) :
    ∃ m : Meter α S, m.measure = μ ∧ ∀ s ∈ C, m.cell s = c s := by
  classical
  let := Ranked.metricSpace α
  have hm {s} (hs : s ∈ C) : MeasurableSet s := by
    rw [← hgen]
    exact measurableSet_generateFrom hs
  let D : Set (MeasuredSets μ) := SetLike.coe ⁻¹' C
  have hD : Dense D :=
    dense_of_generateFrom_isSetRing hC.isSetRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hC.univ_mem, by simp⟩ hgen.symm
  let f : D → α := fun s ↦ c s.1
  have hf : Isometry f := isometry_iff_dist_eq.mpr fun s t ↦
    (dist_eq_rdist ..).trans (hd _ s.2 _ t.2)
  let g (s : Set S) := if hs : MeasurableSet s then hD.extend f ⟨s,hs⟩ else ⊥
  have hg {s} (hs : s ∈ C) : g s = c s :=
    (dite_eq_left (hm hs)).trans (hD.extend_eq hf.continuous ⟨⟨s, hm hs⟩, hs⟩)
  obtain ⟨m,hμ,hc⟩ := exists_of_rdist μ g ((hg hC.empty_mem).trans h₀)
    ((hg hC.univ_mem).trans h₁) (by
      intro s t hs ht
      rw [← dist_eq_rdist]
      unfold g
      erw [dite_eq_left hs, dite_eq_left ht, (extend_isometry hD hf).dist_eq]
      rfl)
  exact ⟨m,hμ, fun s hs ↦ (hc s (hm hs)).trans (hg hs)⟩

theorem exists_of_algebra (μ : Measure S) [IsFiniteMeasure μ] {C : Set (Set S)}
    (hC : IsSetAlgebra C) (hgen : generateFrom C = ‹MeasurableSpace S›)
    (c : Set S → α) (h₀ : c ∅ = ⊥) (h₁ : c univ = ⊤)
    (hi : ∀ {s t}, s ∈ C → t ∈ C → c (s ∩ t) = c s ⊓ c t)
    (hu : ∀ {s t}, s ∈ C → t ∈ C → c (s ∪ t) = c s ⊔ c t)
    (hr : ∀ s ∈ C, μ.real s = rk (c s) - rk (⊥ : α)) :
    ∃ m : Meter α S, m.measure = μ ∧ ∀ s ∈ C, m.cell s = c s := by
  apply exists_of_dense μ hC hgen c h₀ h₁
  intro s hs t ht
  have hm : MeasurableSet (s ∩ t) := by
    rw [← hgen]
    exact measurableSet_generateFrom (hC.inter_mem hs ht)
  rw [rdist_eq, symmDiff_eq_sup_sdiff_inf]
  change _ = μ.real ((s ∪ t) \ (s ∩ t))
  rw [measureReal_sdiff (inter_subset_left.trans subset_union_left) hm, hr _ (hC.union_mem hs ht),
    hr _ (hC.inter_mem hs ht), hu hs ht, hi hs ht, sub_sub_sub_cancel_right]

end OAI.NumberTheory.Langlands.Meter

/-!
## Meters from clopen events
-/

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S : Type*} [MeasurableSpace S]

open MeasurableSpace

/-- Meter extension from cells on a generating algebra of clopen events.
Compactness ensures countable additivity. -/
theorem exists_of_clopen [TopologicalSpace S] [CompactSpace S] [RankCC α] {C : Set (Set S)}
    (hC : IsSetAlgebra C) (hcl : ∀ s ∈ C, IsClopen s)
    (hgen : generateFrom C = ‹MeasurableSpace S›)
    (c : Set S → α) (h₀ : c ∅ = ⊥) (h₁ : c univ = ⊤)
    (hi : ∀ {s t}, s ∈ C → t ∈ C → c (s ∩ t) = c s ⊓ c t)
    (hu : ∀ {s t}, s ∈ C → t ∈ C → c (s ∪ t) = c s ⊔ c t) :
    ∃ m : Meter α S, ∀ s ∈ C, m.cell s = c s := by
  have hn (s) : 0 ≤ rk (c s) - rk (⊥ : α) := sub_nonneg.mpr (rk_mono bot_le)
  let v := hC.isSetRing.addContent_of_union
    (fun s ↦ ENNReal.ofReal (rk (c s) - rk (⊥ : α))) (by simp [h₀]) (by
      intro s t hs ht hd
      rw [← ENNReal.ofReal_add (hn s) (hn t), hu hs ht]
      have h := rk_sup_add_rk_inf (c s) (c t)
      rw [← hi hs ht, hd.inter_eq, h₀] at h
      congr 1
      linarith only [h])
  have hv : v.IsSigmaSubadditive := by
    intro f hf hU
    obtain ⟨t,ht⟩ := (hcl _ hU).isClosed.isCompact.elim_finite_subcover f
      (fun i ↦ (hcl _ (hf i)).isOpen) Subset.rfl
    rw [Subset.antisymm ht (iUnion₂_subset fun i _ ↦ subset_iUnion f i)]
    exact (addContent_biUnion_le hC.isSetRing (fun i _ ↦ hf i)).trans (ENNReal.sum_le_tsum _)
  let μ := v.measure hC.isSetRing.isSetSemiring hgen.ge hv
  have hμ {s} (hs : s ∈ C) : μ s = ENNReal.ofReal (rk (c s) - rk (⊥ : α)) :=
    v.measure_eq hC.isSetRing.isSetSemiring hgen.symm hv hs
  let : IsFiniteMeasure μ := ⟨by rw [hμ hC.univ_mem]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨m,-,hm⟩ := exists_of_algebra μ hC hgen c h₀ h₁ hi hu (by
    intro s hs
    rw [Measure.real, hμ hs, ENNReal.toReal_ofReal (hn _)])
  exact ⟨m,hm⟩

end OAI.NumberTheory.Langlands.Meter
