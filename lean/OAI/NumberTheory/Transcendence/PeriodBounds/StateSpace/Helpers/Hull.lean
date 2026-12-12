module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Body

/-!
# A few disk hull lemmas

Compare Schanuel.Microstates.Convexity (Stable).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {X Y : Type*} [MetricSpace X] [Space X] [WSpace X]
    [MetricSpace Y] [Space Y] [WSpace Y] {s : Set X}

/-- A StateHull or empty. -/
structure DiskClosed (s : Set X) : Prop where
  closed : IsClosed s
  geoconvex : Geoconvex s
  wClosed : WClosed s

lemma StateHull.disk (h : StateHull s) : DiskClosed s := { h with }

lemma DiskClosed.body (h : DiskClosed s) (hne : s.Nonempty) : StateHull s :=
  { h with nonempty := hne }

lemma DiskClosed.iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, DiskClosed (s i)) :
    DiskClosed (⋂ i, s i) where
  closed := isClosed_iInter fun i => (h i).closed
  geoconvex := Geoconvex.iInter fun i => (h i).geoconvex
  wClosed u hu := Set.mem_iInter.mpr fun i =>
    (h i).wClosed u (fun z => Set.mem_iInter.mp (hu z) i)

lemma DiskClosed.all {ι : Sort*} {P : ι → X → Prop} (h : ∀ i, DiskClosed {x | P i x}) :
    DiskClosed {x | ∀ i, P i x} := by
  simpa only [Set.iInter_ofPred] using DiskClosed.iInter h

lemma DiskClosed.preimage (h : DiskClosed s) {f : Y → X} (hi : Isometry f) (hw : WMap f) :
    DiskClosed (f ⁻¹' s) where
  closed := h.closed.preimage hi.continuous
  geoconvex _ ha _ hb t := by
    rw [Set.mem_preimage, hi.map_chord]
    exact h.geoconvex ha hb t
  wClosed u hu := by
    let v : C(Circle, X) := ⟨_, hi.continuous.comp u.continuous⟩
    rw [Set.mem_preimage, hw.map u v (fun _ => rfl)]
    exact h.wClosed v hu

lemma DiskClosed.closedBall (x : X) (r : ℝ) : DiskClosed (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  geoconvex := Geoconvex.closedBall ..
  wClosed u hu := by
    rw [Metric.mem_closedBall, ← wCenter_const x]
    refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le (dist_nonneg.trans (Metric.mem_closedBall.mp (hu 1)))).mpr hu

lemma DiskClosed.hull (h : DiskClosed s) {t : Set X} (g : t ⊆ s) : diskHull t ⊆ s :=
  fun _ hx => hx _ h.closed h.geoconvex h.wClosed g

lemma diskClosed_diskHull (s : Set X) : DiskClosed (diskHull s) :=
  DiskClosed.all fun _ => DiskClosed.all fun c => DiskClosed.all fun g =>
    DiskClosed.all fun w => DiskClosed.all fun _ => ⟨c,g,w⟩

lemma subset_diskHull (s : Set X) : s ⊆ diskHull s :=
  fun _ hx _ _ _ _ h => h hx

lemma body_diskHull (h : s.Nonempty) : StateHull (diskHull s) :=
  (diskClosed_diskHull s).body (h.mono (subset_diskHull s))

lemma image_diskHull [CompleteSpace X] (h : s.Nonempty) {f : X → Y}
    (hi : Isometry f) (hw : WMap f) :
    f '' diskHull s = diskHull (f '' s) :=
  Set.Subset.antisymm
    (Set.image_subset_iff.mpr (((diskClosed_diskHull _).preimage hi hw).hull
      (Set.image_subset_iff.mp (subset_diskHull _))))
    (((body_diskHull h).image hi hw).disk.hull (Set.image_mono (subset_diskHull _)))

end OAI.NumberTheory.Transcendence.PeriodBounds
