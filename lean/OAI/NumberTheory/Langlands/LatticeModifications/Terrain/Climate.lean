module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Folded landscapes

Geometry API for evaluating arithmetic stations.

* `Terrain l y` at a slot-shape map and arithmetic donor. Reference zero,
  scores zero. Aperture independent. Explicit labels even for unused slots.
* `Legal f`: admissible folded geometry for palette shape `f`. Wall allows
  either side per color.
* `Climate`: convergence to a limit point of the admissible range.
* `Safe`: compact containment. In particular `Climate` to some limit;
  also available inside any epoch.
* `land`: year-to-word specialization (Campus), with validity from
  flight and climate.

Thus one can use compact-piece estimates, limits and epochs with the
same hypotheses. Note that moving tags must be bounded in a *compact*
family (not just trust a precision extent tending to infinity). E.g.,
the orbit hull of a scalar in a geometrically decreasing progression.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

structure Terrain (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  colors : Col → S.clock.Color
  side : Col → Bool
  venue : Venue l y

namespace Terrain

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev sched (t : Terrain l y) : Schedule S.clock :=
  ⟨t.side, t.colors, 0, 0⟩

abbrev poses (t : Terrain l y) (A : Badges) : Type :=
  t.venue.Pose A.slots


structure Legal (f : Face) (t : Terrain l y) : Prop where
  legal s : s ∈ f.slots → (t.venue.quake s).Legal
  standard s : s ∈ f.slots → (t.venue.quake s).Standard
  chamber c : c ∈ f →
    S.clock.Strict ((y c.1).order (t.side c)) (t.colors c) ∧
    S.clock.Spread (Real.log p) (t.colors c)

variable {I J : Type}

/-- Convergence on a given palette. -/
structure Climate (U : UFrame I) (f : Face) (T : I → Terrain l y) (t : Terrain l y) :
    Prop extends Legal f t where
  venue : Venue.Limit U f.slots (fun i => (T i).venue) t.venue
  side c : c ∈ f → ∀ᶠ i in U.f, (T i).side c = t.side c
  colors c : c ∈ f → Tendsto (fun i => (T i).colors c) U.f (𝓝 (t.colors c))

/-- A subset admissible, even up to the limit. -/
structure Belt (f : Face) (D : Set (Terrain l y)) : Prop where
  legal ⦃x⦄ : x ∈ D → Legal f x
  limit {I : Type} {U : UFrame I} {T : I → Terrain l y} :
    (∀ᶠ i in U.f, T i ∈ D) → ∃ x, Climate U f T x

def Safe (U : UFrame I) (f : Face) (T : I → Terrain l y) : Prop :=
  ∃ D, Belt f D ∧ ∀ᶠ i in U.f, T i ∈ D

variable {f g : Face} {t : Terrain l y}
  {T : I → Terrain l y} {U : UFrame I} {V : UFrame J}


theorem Safe.limit (h : Safe U f T) : ∃ x, Climate U f T x := by
  obtain ⟨_, b, e⟩ := h
  exact b.limit e

theorem Safe.legal (h : Safe U f T) : ∀ᶠ i in U.f, Legal f (T i) := by
  obtain ⟨_, b, e⟩ := h
  exact e.mono fun _ hi => b.legal hi

theorem Safe.epoch (h : Safe U f T) (E : U.Epoch) :
    ∀ᶠ i in U.f, Safe (E.inn i) f T := by
  obtain ⟨_, b, e⟩ := h
  exact (E.eventually_iff.mp e).mono fun _ hi => ⟨_, b, hi⟩

theorem Safe.reindex (h : Safe U f T) (r : V.Reindex U) : Safe V f (T ∘ r) := by
  obtain ⟨_, b, e⟩ := h
  exact ⟨_, b, r.tendsto.eventually e⟩

theorem Legal.climate (h : Legal f t) (e : ∀ᶠ i in U.f, T i = t) :
    Climate U f T t where
  toLegal := h
  venue _ _ _ _ := e.mono fun i hi => by beta_reduce; rw [hi, sub_self]; exact zero_mem _
  side _ _ := e.mono fun _ h => by rw [h]
  colors _ _ := tendsto_const_nhds.congr' (e.mono fun _ h => by beta_reduce; rw [h])

theorem Legal.safe (h : Legal f t) (e : ∀ᶠ i in U.f, T i = t) : Safe U f T :=
  ⟨{t}, ⟨fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ h, fun E => ⟨_, h.climate E⟩⟩, e⟩

theorem Legal.mono (h : Legal f t) (s : g ⊆ f) : Legal g t where
  legal _ i := h.legal _ (Finset.image_subset_image s i)
  standard _ i := h.standard _ (Finset.image_subset_image s i)
  chamber _ i := h.chamber _ (s i)

theorem Climate.mono (h : Climate U f T t) (s : g ⊆ f) : Climate U g T t where
  toLegal := h.toLegal.mono s
  venue _ i := h.venue _ (Finset.image_subset_image s i)
  side _ i := h.side _ (s i)
  colors _ i := h.colors _ (s i)

theorem Belt.mono {D} (h : Belt f (l := l) (y := y) D) (s : g ⊆ f) : Belt g D where
  legal _ i := (h.legal i).mono s
  limit x := (h.limit x).imp fun _ h => h.mono s

theorem Safe.mono (h : Safe U f T) (s : g ⊆ f) : Safe U g T := by
  obtain ⟨_, b, e⟩ := h
  exact ⟨_, b.mono s, e⟩

/-- Canonical sigil microlens. -/
abbrev lens (z : Badge → ℕ) : MicroLens := ⟨fun i => zoomMicro i.2, z⟩

def land (T : I → Terrain l y) (t : Terrain l y) (z : I → Badge → ℕ) : Station I l y where
  x := Badge.chip
  lens i := lens (z i)
  s i := (T i).sched
  s0 := t.sched
  v i := (T i).venue
  v0 := t.venue


structure On (U : UFrame I) (f : Face) (A : Badges) (z : I → Badge → ℕ) : Prop where
  face : A.face ⊆ f
  flight : Flight U A Badge.chip (fun i => (lens (z i)).micro)

variable {A B : Badges} {z : I → Badge → ℕ}

theorem On.col (h : On U f A z) {b} (hb : b ∈ A) : b.col ∈ f :=
  h.face (Finset.mem_image_of_mem _ hb)

theorem On.slots (h : On U f A z) : A.slots ⊆ f.slots := by
  intro _ hi
  obtain ⟨_, hb, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image_of_mem Prod.fst (h.col hb)

theorem On.sub (h : On U f A z) (s : B ⊆ A) : On U f B z :=
  ⟨(Finset.image_subset_image s).trans h.face, h.flight.mono s⟩

theorem Climate.valid (h : Climate U f T t) (a : On U f A z) : (land T t z).Valid U A where
  legal _ i := h.legal _ (a.slots i)
  standard _ i := h.standard _ (a.slots i)
  v _ i := h.venue _ (a.slots i)
  strict _ hb := h.chamber _ (a.col hb)
  s := {
    side := fun _ hb => h.side _ (a.col hb)
    color := fun _ hb => h.colors _ (a.col hb)
    reference := fun _ _ => tendsto_const_nhds
    score := fun _ _ => tendsto_const_nhds
  }
  flight := a.flight

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
