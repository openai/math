module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CloudComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.MetricClosure

/-!
# Points on a screen

We use two membership predicates: criterion for the
ambient origin component; and for the (completed) small space.
Adapts Conjecture.Template.Close.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice OAI.Analysis Circuit Presentation

variable [Hot] {ι : Type} {m : ValuedScale ι} (s : Screen m) {X : Safe m}

abbrev display (x : Track X) : Ground s.C (s.row X) := x.showOn s

/-- Component. -/
def InFrame (x : Track X) : Prop := Same (zeroPt s.C (s.row X)) (s.display x)

/-- In the Hall. -/
def Sharp (x : Track X) : Prop := Settled .good (s.display x)

open Classical in
def view (x : Track X) : Room s.C (s.row X) :=
  if h : s.InFrame x then ⟨_,h⟩ else roomO ..

abbrev cell (x : Track X) : Hall s.C (s.row X) := (s.play x).realize _

variable {s} {x y : Track X}

lemma InFrame.val (h : s.InFrame x) : (s.view x).val = s.display x := by rw [view,dite_eq_left h]

lemma InFrame.call (h : s.InFrame x) (k : s.InFrame y) (r : ℝ) :
    liftH (call (s.view x) (s.view y) r) = call (s.display x) (s.display y) r := by
  rw [← h.val, ← k.val, Component.liftH_call]

lemma InFrame.eq (h : s.InFrame x) (k : s.InFrame y) :
    s.display x = s.display y ↔ s.view x = s.view y := by
  rw [← h.val, ← k.val, Component.val_injective.eq_iff]

lemma Sharp.frame (h : s.Sharp x) : s.InFrame x := Settled.same h

lemma sharp_of_cell (z : Hall s.C (s.row X)) (e : z.val = s.display x) :
    s.Sharp x := by rw [Sharp, ← e]; exact z.settled

lemma Sharp.val (h : s.Sharp x) : (s.cell x).val = s.display x := by
  let y := Zone.ofSettled _ h
  rw [show s.cell x = y from Track.realize_eq _ _ rfl]; rfl

lemma Sharp.point (h : s.Sharp x) : (s.cell x).point = s.view x :=
  Component.ext (h.val.trans h.frame.val.symm)

lemma Sharp.dist (h : s.Sharp x) (k : s.Sharp y) :
    dist (s.cell x) (s.cell y) = dist (s.view x) (s.view y) := by
  rw [← h.point, ← k.point]
  rfl

lemma sharp_wire {a : ι → ℝ} {ha} (h : s.InFrame (Track.wire X a ha)) :
    s.Sharp (Track.wire X a ha) := by
  refine Settled.of_valid ?_ h
  rw [display,Track.showOn,s.play_wire,Track.lat_wire]
  exact (Scroll.good_wire ..).lat _

variable (s)

lemma sharp_zero : s.Sharp (Track.wireAt X 0) :=
  sharp_of_cell (hallO ..) (Track.showOn_wire_zero s).symm

lemma cell_zero : s.cell (Track.wireAt X 0) = hallO .. :=
  Zone.ext ((s.sharp_zero).val.trans (Track.showOn_wire_zero s))

lemma view_zero : s.view (Track.wireAt X 0) = roomO .. := by
  rw [← (s.sharp_zero).point, cell_zero]; rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen
