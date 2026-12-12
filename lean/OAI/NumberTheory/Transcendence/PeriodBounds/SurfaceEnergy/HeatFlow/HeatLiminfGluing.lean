module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalLowerBounds
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Gluing liminf comparisons on opens
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open TopologicalSpace

namespace Pack

private lemma plus (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + liminf b atTop ≤ liminf (a+b) atTop := by
  rw [liminf_eq (u := a), liminf_eq (u := b)]
  rw [ENNReal.sSup_add (by exact ⟨0, Eventually.of_forall fun _ => bot_le⟩)]
  refine iSup₂_le fun x hx => ?_
  rw [ENNReal.add_sSup (by exact ⟨0, Eventually.of_forall fun _ => bot_le⟩)]
  refine iSup₂_le fun y hy => ?_
  rw [liminf_eq]
  apply le_sSup
  exact (Eventually.and hx hy).mono fun _ p => add_le_add p.1 p.2

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S]

lemma compact_main (ν : Measure S) {s} (hs : IsOpen s) {x y : ℝ≥0∞}
    (h : ∀ K, K ⊆ s → IsCompact K → ν K + x ≤ y) : ν s + x ≤ y := by
  have reg := (Measure.InnerRegularWRT.isCompact_isClosed ν).trans
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace ν)
  by_cases htop : y = ⊤
  · rw [htop]; exact le_top
  have hx : x ≤ y := by simpa using h ∅ (empty_subset _) isCompact_empty
  calc
    _ ≤ (y - x) + x := by
      gcongr
      rw [reg.measure_eq_iSup hs]
      exact iSup_le fun K => iSup₂_le fun hk hc =>
        ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top htop hx) (h K hk hc)
    _ = _ := tsub_add_cancel_of_le hx

lemma compact (ν : Measure S) {s} (hs : IsOpen s) {y}
    (h : ∀ K, K ⊆ s → IsCompact K → ν K ≤ y) : ν s ≤ y := by
  simpa using compact_main ν hs (x := 0) (y := y)
    (fun K hk hc => by simpa using h K hk hc)

variable [OpensMeasurableSpace S] {ν : Measure S} {μ : ℕ → Measure S}

@[expose]
def Fine (ν : Measure S) (μ : ℕ → Measure S) (s : Set S) :=
  ∀ t : Set S, IsOpen t → t ⊆ s → ν t ≤ liminf (fun i => μ i t) atTop

lemma union {s t} (hs : IsOpen s) (ht : IsOpen t)
    (h : Fine ν μ s) (k : Fine ν μ t) : Fine ν μ (s ∪ t) := by
  intro w hw hsub
  let a := w ∩ s
  have ha : IsOpen a := hw.inter hs
  calc
    ν w ≤ ν a + ν (w \ s) := by
      simpa [a] using measure_union_le (μ := ν) a (w \ s)
    _ ≤ liminf (fun i => μ i w) atTop := by
      refine compact_main ν ha fun K hK hc => ?_
      obtain ⟨L, hl, hkl, hla⟩ := exists_compact_between hc ha hK
      let b := (w ∩ t) \ L
      have hb : IsOpen b := (hw.inter ht).sdiff hl.isClosed
      have hwb : w \ s ⊆ b := fun _ hx =>
        ⟨⟨hx.1, (hsub hx.1).resolve_left hx.2⟩, fun hL => hx.2 (hla hL).2⟩
      have hi := interior_subset.trans hla
      calc
        _ ≤ _ := add_le_add
          ((measure_mono hkl).trans (h _ isOpen_interior (hi.trans inter_subset_right)))
          ((measure_mono hwb).trans (k b hb (fun _ hx => hx.1.2)))
        _ ≤ _ := plus _ _
        _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i => by
          rw [Pi.add_apply, ← measure_union _ hb.measurableSet]
          · exact measure_mono (union_subset (hi.trans inter_subset_left) (fun _ hx => hx.1.1))
          · exact disjoint_left.mpr fun _ h1 h2 => h2.2 (interior_subset h1))

lemma glue {s} (hs : IsOpen s)
    (h : ∀ x ∈ s, ∃ w, IsOpen w ∧ x ∈ w ∧ Fine ν μ w) :
    ν s ≤ liminf (fun i => μ i s) atTop := by
  refine compact ν hs fun K hK hc => ?_
  let P t := ∃ w, IsOpen w ∧ t ⊆ w ∧ Fine ν μ w
  suffices hp : P K by
    obtain ⟨w, hw, hk, hw'⟩ := hp
    exact ((measure_mono (subset_inter hk hK)).trans
      (hw' _ (hw.inter hs) inter_subset_left)).trans
        (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono inter_subset_right))
  refine hc.induction_on ?_ ?_ ?_ ?_
  · refine ⟨∅, isOpen_empty, Subset.rfl, fun t _ ht => ?_⟩
    rw [subset_empty_iff.mp ht, measure_empty]
    exact bot_le
  · rintro _ _ hab ⟨w, hw, hb, hw'⟩
    exact ⟨w, hw, hab.trans hb, hw'⟩
  · rintro _ _ ⟨a, ha, hsa, ha'⟩ ⟨b, hb, htb, hb'⟩
    exact ⟨_, ha.union hb, union_subset_union hsa htb, union ha hb ha' hb'⟩
  · intro x hx
    obtain ⟨w, hw, hxw, hw'⟩ := h x (hK hx)
    exact ⟨w, mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hxw), w, hw, Subset.rfl, hw'⟩

end Pack

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
