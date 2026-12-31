module
public import OAI.NumberTheory.Langlands.Reservoir.Deckhand
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.RivetTest
import OAI.NumberTheory.Langlands.Reservoir.River.Boat.Moor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT Filter DG _root_.CategoryTheory
namespace River.Boat

variable {I δ ι : Type} [AddCommGroup δ] {R : River I}
  {b : R.Boat} {F : Folio b.M δ ι}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0, 0}]
  {w : Width} {l : F.Liner (R.eye F.U w)}

variable {L : Lab ι} {m : Seal.Mode}
  [Rollout.Tools]

/-- Main raw L inputs, from a scan. -/
lemma beach (n : l.Bare)
    (scan : ∃ s : Scan (F.gen L m) F.roll, s.Detects F.studio.test.high) :
    Sails (E := (F.venue L m).C) w (F.gen L m) ∧ Rivet (F.gen L m) := by
  obtain ⟨_, h⟩ := scan
  exact ⟨⟨fun k x => sail n k x (C := (F.venue L m).C.triCat) h⟩,
    Folio.Liner.rivet n.toTracks h⟩

variable [Db.Law] [BUP.Law] [F.U.CI]
  {e : Performance (F.venue L m).C F.thread}
  {q : (R.eye F.U w).Watts}
  {r : (l.glass L m).Ready}

@[expose] def deck
    (c : (l.wind q r).Cue e.action) (h : c.Plays)
    (live : ∀ x, ∀ᶠ p in F.studio.test.high, F.roll.live x p) :
    Deckhand (F.gen L m) e where
  clear := h.op.clear
  iso x a := (c.sit x a).untri
  push x _ _ g := h.spot x g (live x)

abbrev voucher (r : (l.glass L m).Ready) (p) :
    Receipt (F.gen L m) F.roll (l.view.cat ⋙ Db.stepUp F.U (ap R.P w))
      ((l.glass L m).atEye p) p where
  iso x hx := r.step x p hx
  square e hx hy := r.chart.naturality e p hx hy

end River.Boat
end OAI.NumberTheory.Langlands.Reservoir
