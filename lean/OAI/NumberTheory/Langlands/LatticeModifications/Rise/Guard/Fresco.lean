module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Prismatic
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab

/-!
# Guard inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Rise.Guard

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} {g : Rise l B} {y : ℕ → S.QuakeShape}
  {Z : Finset ℕ} (G : g.Guard y Z) {I : Type*}

def fresco (s : Schedule S.clock) (x : Badge → Chip) (P : Reserve)
    (a : Badges) : g.Pigments :=
  fun i => s.dab x P (a.atSlot (G.slot i))

lemma views_iff {Z'} : G.view.Views Z' ↔ Z = Z' := by
  constructor
  · intro h
    ext i
    constructor
    · intro hi
      obtain ⟨j,e⟩ := G.views.surj ⟨_,hi⟩
      exact (show _ = i from e) ▸ h.mem j
    · intro hi
      obtain ⟨j,e⟩ := h.surj ⟨_,hi⟩
      exact (show _ = i from e) ▸ G.views.mem j
  · rintro rfl
    exact G.views

variable [Fintype B] [DecidableEq B] (v : I → Venue l y)

def watcher : Campaign.Watcher v (g.shape g.base) where
  view := G.view
  scene i := g.scene g.base (G.tags (v i))
  sees _ := G.sees _

lemma watcher_views : (G.watcher v).view.Views Z := G.views

lemma watcher_strings (i) (a : (v i).Pose Z) :
    (G.watcher v).strings (G.watcher_views v) i a =
      Rise.strings g.base (G.sites subset_rfl a) :=
  (G.strings_sites g.base _ a).symm

lemma watcher_label (i) (a : (v i).Pose Z) :
    (G.watcher v).label (G.watcher_views v) i a =
      Rise.label (G.sites subset_rfl a) :=
  (G.label_sites _ a).symm

end Rise.Guard
end OAI.NumberTheory.Langlands.LatticeModifications
