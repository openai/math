module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GHZ

/-!
# Comparing the same data across clouds

A stage sets the **outer** ultrafilter (B) and step size.
It also sets a coefficient field in which our outer tests are defined.
A cloud may have a colder inner ultrafilter over it, with step unchanged.
Adapts Conjecture.Template.Stage, see there also for credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Filter Topology

variable {ι : Type}

/-- Presentation over a given stage. 'Armed' is not imposed here. -/
structure Screen (m : ValuedScale ι) where
  κ : Type
  C : PriceSystem κ
  atIndex : κ → ι
  follows : Tendsto atIndex C.U m.U
  step (j) : C.step j = m.step (atIndex j)
  field : m.K ≤ C.K
  allows {n} : m.fire.Allows n → C.fire.Allows n

namespace Screen

@[implicit_reducible]
def live (C : PriceSystem ι) : Screen C.mood :=
  ⟨ι, C, id, tendsto_id, fun _ => rfl, le_rfl, id⟩

variable {m : ValuedScale ι} (s : Screen m)

abbrev row (X : Safe m) : Safe s.C.mood := Safe.mkOf _ (fun j => X (s.atIndex j))

variable {X Y : Safe m}

lemma hasRate {r : ℝ} (h : X.HasRate r) : (s.row X).HasRate r := by
  unfold Safe.HasRate
  simp_rw [s.step]
  exact Tendsto.comp h s.follows

lemma warm (h : X.Warm) : (s.row X).Warm := by
  obtain ⟨L,hL,d⟩ := h.smooth
  exact (s.hasRate h.hasRate).warm (s.allows hL) fun _ => d _

lemma rate (h : X.Warm) : (s.row X).rate = X.rate :=
  (s.hasRate h.hasRate).rate

lemma cap {α : Type} [LE α] {x : ι → α} (h : Cap m.U x) : Cap s.C.U (x ∘ s.atIndex) :=
  ⟨_, s.follows.eventually h.choose_spec⟩

@[implicit_reducible]
def play (x : Track X) : Track (s.row X) where
  tile j := x.tile (s.atIndex j)
  rad := by
    simp_rw [s.step]
    exact s.cap x.rad
  sites := s.cap x.sites
  field _ _ _ := s.field (x.field _ _ _)

lemma play_signed (g : ∀ i, AddCommGroup (X i)) (b t : ι → ℝ) (hb ht) :
    s.play (Track.signed X g b t hb ht) =
      Track.signed (s.row X) (fun j => g (s.atIndex j))
        (b ∘ s.atIndex) (t ∘ s.atIndex) (s.cap hb) (s.cap ht) := by
  ext
  simp only [Track.signed,play,s.step]
  rfl

lemma play_wire (b : ι → ℝ) (hb) :
    s.play (Track.wire X b hb) = Track.wire (s.row X) (b ∘ s.atIndex) (s.cap hb) := by
  ext
  simp only [Track.wire,play,s.step]
  rfl

end Screen

namespace Track

variable {m : ValuedScale ι} (s : Screen m) {X : Safe m}

/-- Over a stage, the same outer track yields points of various cloud lattices. -/
def showOn (x : Track X) : Ground s.C (s.row X) :=
  (s.play x).lat s.C

lemma showOn_wire_zero : (wireAt X 0).showOn s = zeroPt s.C (s.row X) := by
  rw [showOn,wireAt,s.play_wire]
  exact lat_wire_zero ..

end Track

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
