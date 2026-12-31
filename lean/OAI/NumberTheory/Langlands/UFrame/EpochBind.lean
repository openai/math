module

public import OAI.NumberTheory.Langlands.UFrame.Epoch

/-!
# Epochs and iterated limits

An epoch's inner fibers unify statements of timing without explicitly
exhibiting composites each time. Comparable epochs nest in the strong
sense `Epoch.refine`: each earlier fiber is itself synthesized from
later fibers.

For the bind of two frames, we can lift epochs on either frame.
These lifts satisfy `Epoch.Traces` to the original fibers, as do
literal sections in the opposite direction when lifting from the
second factor.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} {U : UFrame I}

namespace Epoch

variable {E F : U.Epoch}

lemma Frozen.pair {X : Type*} {Y : Type*} {x : I → X} {y : I → Y}
    (hx : E.Frozen x) (hy : E.Frozen y) :
    E.Frozen (fun i => (x i, y i)) :=
  (hx.and hy).mono fun _ h => (h.1.and h.2).mono fun _ w => Prod.ext w.1 w.2

theorem reflects (E : U.Epoch) (P : I → Prop) :
    ∀ᶠ i in U.f, (∀ᶠ j in (E.inn i).f, P j) ↔ P i := by
  by_cases h : ∀ᶠ i in U.f, P i
  · exact ((E.eventually_iff.mp h).and h).mono fun _ ⟨a,b⟩ => iff_of_true a b
  · replace h := Ultrafilter.eventually_not.mpr h
    exact ((E.eventually_iff.mp h).and h).mono fun _ ⟨a,b⟩ =>
      iff_of_false (Ultrafilter.eventually_not.mp a) b

/-- If one epoch refines another then resampling inside the second
preserves the first's fibers. Holds simultaneously for all predicates. -/
theorem refine (h : E ≤ F) :
    ∀ᶠ i in U.f, ∀ P : I → Prop,
      (∀ᶠ j in (E.inn i).f, P j) ↔ ∀ᶠ j in (E.inn i).f, ∀ᶠ k in (F.inn j).f, P k := by
  -- diagonal counterexample indexed by first-fiber identity
  let wrong (V : UFrame I) (P : I → Prop) :=
    ¬((∀ᶠ j in V.f, P j) ↔ ∀ᶠ j in V.f, ∀ᶠ k in (F.inn j).f, P k)
  let P i := Classical.epsilon (wrong (E.inn i))
  have pE : E.Frozen P := (show E.Frozen E.inn from E.fixed).comp
    (fun V => Classical.epsilon (wrong V))
  have pF := pE.mono h
  have step : ∀ᶠ j in U.f, (∀ᶠ k in (F.inn j).f, P j k) ↔ P j j := by
    filter_upwards [pF, F.reflects (fun k => P k k)] with j hj hj'
    exact (eventually_congr (hj.mono fun k e => show P j k ↔ P k k from by rw [e])).trans hj'
  filter_upwards [pE, E.eventually_iff.mp step] with i hi step' Q
  have s : ¬wrong (E.inn i) (P i) := by
    apply not_not.mpr
    symm
    refine eventually_congr ?_
    filter_upwards [hi, step'] with j hj hj'
    simpa only [hj] using hj'
  exact not_not.mp (fun hQ => s (Classical.epsilon_spec ⟨Q,hQ⟩))

theorem tendsto {X : Type*} {f : I → X} {l : Filter X} (E : U.Epoch)
    (hf : ∀ᶠ i in U.f, Tendsto f (E.inn i).f l) : Tendsto f U.f l :=
  fun _ h => E.eventually_iff.mpr (hf.mono fun _ w => w h)

theorem weaken {X : Type*} {f : I → X} {l : Filter X} (h : E ≤ F)
    (hf : ∀ᶠ i in U.f, Tendsto f (F.inn i).f l) :
    ∀ᶠ i in U.f, Tendsto f (E.inn i).f l := by
  filter_upwards [refine h, E.eventually_iff.mp hf] with i r hf' s hs
  exact (r _).mpr (hf'.mono fun _ w => w hs)

section

variable {J : Type*} {V : UFrame J} {f : J → I} {E' : V.Epoch}

/-- Strict pushforward of inner fibers. Does not require the underlying
map to respect exterior frames. -/
def Traces (f : J → I) (E : U.Epoch) (E' : V.Epoch) : Prop :=
  ∀ j, Tendsto f (E'.inn j).f (E.inn (f j)).f

lemma Traces.id (E : U.Epoch) : Traces id E E := fun _ => tendsto_id

lemma Traces.comp {K : Type*} {W : UFrame K} {g : K → J} {E'' : W.Epoch}
    (h : Traces f E E') (k : Traces g E' E'') :
    Traces (f ∘ g) E E'' :=
  fun _ => (h _).comp (k _)

lemma Traces.eventually_iff (h : Traces f E E') (j : J) {P : I → Prop} :
    (∀ᶠ i in (E.inn (f j)).f, P i) ↔ ∀ᶠ k in (E'.inn j).f, P (f k) := by
  unfold UFrame.f
  rw [← (E.inn _).ultra.unique (h j)]
  rfl

end
end Epoch

section
variable {J : Type*} {V : UFrame J}

/-- A reindexing, equipped with a compatible lifting of timing. -/
structure Playback (U : UFrame I) (V : UFrame J) where
  r : V.Reindex U
  up : U.Epoch → V.Epoch
  mono : Monotone up
  traces (E : U.Epoch) : Epoch.Traces r E (up E)

namespace Playback

variable (s : Playback U V)

lemma frozen {X : Type*} {E : U.Epoch} {x : I → X} (h : E.Frozen x) :
    (s.up E).Frozen (fun j => x (s.r j)) := by
  have h' : ∀ᶠ j in V.f, ∀ᶠ i in (E.inn (s.r j)).f, x i = x (s.r j) :=
    s.r.eventually_iff.mpr h
  exact h'.mono fun j hj => ((s.traces E).eventually_iff j).mp hj

lemma preserves {X : Type*} {E : U.Epoch} {x : I → X} {l : Filter X}
    (h : ∀ᶠ i in U.f, Tendsto x (E.inn i).f l) :
    ∀ᶠ j in V.f, Tendsto (fun k => x (s.r k)) ((s.up E).inn j).f l := by
  have h' : ∀ᶠ j in V.f, Tendsto x (E.inn (s.r j)).f l := s.r.eventually_iff.mpr h
  exact h'.mono fun j hj => hj.comp (s.traces E j)
end Playback
end

section
variable {J : I → Type*} (V : ∀ i, UFrame (J i))

def Epoch.left (E : U.Epoch) : (U.bind V).Epoch where
  inn p := (E.inn p.1).bind V
  eventually_iff {P} := by
    simp only [eventually_bind, eventually_const]
    exact E.eventually_iff
  fixed := by
    simp only [eventually_bind, eventually_const]
    exact E.fixed.mono fun _ h => h.mono fun _ e => by rw [e]

lemma Epoch.le_iff (E F : U.Epoch) :
    E ≤ F ↔ ∀ᶠ i in U.f, ∀ᶠ j in (F.inn i).f, E.inn j = E.inn i := .rfl

lemma Epoch.left_inn (E : U.Epoch) :
    (E.left V).inn = fun p => (E.inn p.1).bind V := rfl

lemma Epoch.left_mono : Monotone (Epoch.left (U := U) V) := by
  intro E F h
  rw [Epoch.le_iff, Epoch.left_inn, Epoch.left_inn]
  rw [Epoch.le_iff] at h
  refine (U.eventually_bind).mpr (h.mono fun i hi => Eventually.of_forall fun _ => ?_)
  exact ((F.inn i).eventually_bind).mpr (hi.mono fun _ g => Eventually.of_forall fun _ =>
    congrArg (fun W => W.bind V) g)

/-- Lift timing of the left factor. -/
def leftPlayback (U : UFrame I) (V : ∀ i, UFrame (J i)) :
    Playback U (U.bind V) where
  r := U.bindFst V
  up := Epoch.left V
  mono := Epoch.left_mono V
  traces E p := ((E.inn p.1).bindFst V).tendsto

end

section
variable {J : Type*} {V : UFrame J}

/-- Bind with constant family at the inner stage. -/
abbrev bindConst (U : UFrame I) (V : UFrame J) := U.bind (fun _ => V)

def Epoch.right (U : UFrame I) (E : V.Epoch) : (U.bindConst V).Epoch where
  inn p := ⟨(E.inn p.2).ultra.map (Sigma.mk p.1)⟩
  eventually_iff {P} := by
    rw [eventually_bind, eventually_bind]
    apply eventually_congr (Eventually.of_forall ?_)
    intro i
    exact E.eventually_iff
  fixed := by
    rw [eventually_bind]
    refine Eventually.of_forall fun i => E.fixed.mono fun j h => ?_
    let g (V : UFrame J) : UFrame ((_:I) × J) := ⟨V.ultra.map (Sigma.mk i)⟩
    change ∀ᶠ k in (E.inn j).f, g (E.inn k) = g (E.inn j)
    exact h.mono fun _ => congrArg g

/-- Lift timing of the right factor. -/
def rightPlayback (U : UFrame I) (V : UFrame J) :
    Playback V (U.bindConst V) where
  r := ⟨fun p => p.2, fun _ h =>
    (eventually_bind U).mpr (Eventually.of_forall fun _ => h)⟩
  up := Epoch.right U
  mono := by
    intro E F h
    refine (eventually_bind U).mpr (Eventually.of_forall fun i =>
      Eventually.mono h fun j h => ?_)
    let g (V : UFrame J) : UFrame ((_:I) × J) := ⟨V.ultra.map (Sigma.mk i)⟩
    change ∀ᶠ k in (F.inn j).f, g (E.inn k) = g (E.inn j)
    exact h.mono fun _ => congrArg g
  traces _ _ _ h := h

lemma Epoch.traces_right (U : UFrame I) (E : V.Epoch) (i : I) :
    Traces (Sigma.mk i) (E.right U) E := fun _ _ h => h

lemma Epoch.left_le_right (E : U.Epoch) (F : V.Epoch) :
    E.left (fun _ => V) ≤ F.right U := by
  refine Eventually.of_forall fun p => ?_
  change ∀ᶠ _ in (F.inn p.2).f, (E.inn p.1).bindConst V = _
  exact Eventually.of_forall fun _ => rfl

end
end OAI.NumberTheory.Langlands.UFrame
