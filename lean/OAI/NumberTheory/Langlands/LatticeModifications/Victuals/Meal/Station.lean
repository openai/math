module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom

/-!
# A filter on noble refinements at fixed layer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}

/-- We don't need directedness. "Eventually" means from any station there
is a further station on which this holds for all later stations. -/
structure Station (Y : Model O T) where
  X : Model O T
  down : X.Hoist Y
  noble : down.Noble

abbrev Walk (Y : Model O T) := Y.farm.param.Touch
abbrev drops {X : Model O T} (f : X.Hoist Y) : Walk X → Walk Y :=
  f.farmMap.drop rfl

namespace Station

variable {i j : Station Y}

instance : Preorder (Station Y) where
  le i j := ∃ a : j.X.Hoist i.X, a.trans i.down = j.down
  le_refl i := ⟨Model.Hoist.id _, rfl⟩
  le_trans _ _ _ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b.trans a, by rw [← hb, ← ha]; rfl⟩

end Station

def often (Y : Model O T) : Filter (Station Y) where
  sets := {s | ∀ i, ∃ j ≥ i, ∀ k ≥ j, k ∈ s}
  univ_sets i := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h g i := by
    obtain ⟨j, ij, hj⟩ := h i
    exact ⟨j, ij, fun k jk => g (hj k jk)⟩
  inter_sets h g i := by
    obtain ⟨j, ij, hj⟩ := h i
    obtain ⟨k, jk, hk⟩ := g j
    exact ⟨k, ij.trans jk, fun l kl => ⟨hj l (jk.trans kl), hk l kl⟩⟩

def till (Y : Model O T) (u : ℝ) : Till S (Walk Y) where
  money := u
  Stage := Station Y
  filter := often Y
  O _ := O
  farm i := i.X.farm
  look i := drops i.down
  traded := ⊤

lemma eventually_iff {p : Station Y → Prop} :
    (∀ᶠ i in often Y, p i) ↔ ∀ i, ∃ j ≥ i, ∀ k ≥ j, p k :=
  Iff.rfl

lemma later {p : Station Y → Prop} (hp : ∀ᶠ i in often Y, p i) (i) :
    ∃ j ≥ i, p j := by
  obtain ⟨j, ij, hj⟩ := eventually_iff.mp hp i
  exact ⟨j, ij, hj j le_rfl⟩

lemma Station.clean (i : Station Y) : i.X.farm.job.Clean :=
  Model.Hoist.Noble.clean i.noble

lemma Station.season [SeasonAPI S] (i : Station Y) (h : Y.Season d) :
    i.X.Season d :=
  h.refine i.noble

variable [LiftAPI R.toGround]

lemma neBot (h : Y.Season d) : (often Y).NeBot := by
  constructor
  intro e
  have hh : ∀ᶠ _ in often Y, False := by rw [e]; exact eventually_bot
  obtain ⟨_, _, hf⟩ := later (p := fun _ => False) hh
    ⟨_, _, Model.Hoist.noble_id h.climate.toClean⟩
  exact hf

def Station.extend (i : Station Y) (h : Y.Season d) {X : Model O T}
    (a : X.Hoist i.X) (ha : a.Noble) : Station Y :=
  ⟨X, a.trans i.down, Model.Hoist.Noble.trans ha i.noble h.climate.toClean⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
