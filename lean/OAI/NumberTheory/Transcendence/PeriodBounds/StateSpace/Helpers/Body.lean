module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateHull

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {X Y : Type*} [MetricSpace X] [Space X] [WSpace X]
    [MetricSpace Y] [Space Y] [WSpace Y] {s : Set X}

lemma univ [Nonempty X] : StateHull (Set.univ : Set X) :=
  ⟨isClosed_univ, Geoconvex.univ, fun _ _ => trivial, Set.univ_nonempty⟩

variable [CompleteSpace X]

lemma image (hs : StateHull s) {f : X → Y} (hi : Isometry f) (hw : WMap f) :
    StateHull (f '' s) where
  closed := hi.isClosedEmbedding.isClosedMap s hs.closed
  geoconvex := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t
    exact ⟨_, hs.geoconvex hx hy _, hi.map_chord x y t⟩
  wClosed u hu := by
    choose x hx h using hu
    let v : C(Circle, X) := ⟨x,
      hi.isClosedEmbedding.isInducing.continuous_iff.mpr
        (u.continuous.congr fun z => (h z).symm)⟩
    exact ⟨_, hs.wClosed v hx, hw.map _ _ h⟩
  nonempty := hs.nonempty.image f

lemma range [Nonempty X] {f : X → Y} (hi : Isometry f) (hw : WMap f) :
    StateHull (Set.range f) := by simpa using univ.image hi hw

lemma tube (hs : StateHull s) {r : ℝ} (hr : 0 ≤ r) :
    StateHull {x | ∃ y ∈ s, dist x y ≤ r} := by
  have p := hs.geoconvex.projects hs.closed.isComplete hs.nonempty
  have c := (hs.geoconvex.lipschitz_project hs.closed.isComplete hs.nonempty).continuous
  have closest (x : X) : (∃ y ∈ s, dist x y ≤ r) ↔ dist x (project s x) ≤ r :=
    ⟨fun ⟨_,h,g⟩ => ((p x).dist_le h).trans g, fun h => ⟨_, (p x).mem, h⟩⟩
  constructor
  · simp_rw [closest]
    exact isClosed_le (continuous_id.dist c) continuous_const
  · rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩ t
    refine ⟨_, hs.geoconvex ha hb t, (dist_chord_le ..).trans ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.prop.2))
      (mul_le_mul_of_nonneg_left hy t.prop.1)).trans (by linarith)
  · intro u hu
    let v : C(Circle, X) := ⟨_, c.comp u.continuous⟩
    refine ⟨_, hs.wClosed v (fun z => (p (u z)).mem),
      (lipschitz_wCenter.dist_le_mul u v).trans ?_⟩
    rw [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le hr).mpr fun z => (closest _).mp (hu z)
  · obtain ⟨x,hx⟩ := hs.nonempty
    exact ⟨x,x,hx,by simpa using hr⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.StateHull
