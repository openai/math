module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI

/-!
# Shrinking the pocket

For Currency gauges, batteries can be arranged in an arbitrarily small
bank within the pocket. This way gauges need not have been declared with
support disjoint from the whole pocket.

`Pocketlet.shrink` does this for the venue and hall. The choice of battery
peels is immaterial here: we can make the new choice, pass a deal to
these halls, use it to calculate the gallery, and use the gallery even on
the original game. Compare `Ledger`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

universe u v w

structure Pocketlet (T : Store.{0}) (r : T.Region) where
  zone : T.Region
  le : zone ≤ r
  bank : T.Bank zone

namespace Pocketlet

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  (s : Pocketlet T r)

lemma exists_avoiding {z : T.Region} (b : T.Bank r) (h : T.Tiny z) :
    ∃ s : Pocketlet T r, Disjoint s.zone z :=
  ⟨⟨r \ z, sdiff_le, b.sdiff h⟩, disjoint_sdiff_self_left⟩

lemma peels (p : Stage.Peels d r) : Stage.Peels d s.zone := by
  intro B hb
  obtain ⟨e⟩ := p B hb
  obtain ⟨m, hm⟩ := s.bank
  exact ⟨Pocket.package (d.moveIso m (Pocket.fruit e))
    ((d.supports_move m (Pocket.fruit e).hom).mono hm)⟩

/-- Keep comparison of projections cheap in the presence of
potentially very different underlying insertions. We are changing pocket,
so *not* expecting to identify the old and new insertions.
Expose the new insertion by `Venue.hall_insert`. -/
opaque wrapped {α : Type} (a : α) : {x // x = a} := ⟨a, rfl⟩

abbrev shrink (x : Venue.{u} d r) : Venue d s.zone where
  cat := x.cat
  peel := s.peels x.peel
  ix := x.ix
  stage := {
    cast := (Pocket.ofLE d s.le).seq x.stage.cast
    view := x.stage.view
    wire := x.stage.wire
    read i := (x.stage.read i).pre (Pocket.ofLE d s.le)
  }
  cap := wrapped _

variable [Abel E] [Measured E] {x : Venue.{u} d r} {y : Venue.{v} d r} {z : Venue.{w} d r}
  {M : Type}

lemma hall_good (h : x.hall.Good) : (s.shrink x).hall.Good := by
  erw [Venue.hall_eq]
  exact ((s.shrink x).stage.adapted (s.shrink x).peel (show F.Scales 1 from h.scale)
    (fun i => (h.atom i).pos)).good

abbrev deal (D : Deal x.hall y.hall M) :
    Deal (s.shrink x).hall (s.shrink y).hall M :=
  ⟨D.ker, D.mass⟩

variable {g : Landing S}

abbrev port (p : Port x.hall g) : Port (s.shrink x).hall g :=
  ⟨p.send, p.seed, p.idx, p.ext, p.compare⟩

abbrev booth (e : Booth x.hall) : Booth (s.shrink x).hall :=
  ⟨e.shape, e.idx, e.price, e.edge, e.move⟩

variable {D : Deal x.hall y.hall M} {D' : Deal z.hall y.hall M}
  {e : Booth z.hall} {p : Port x.hall g} {q : Port z.hall g}

lemma overlap (h : Overlap D D' e p q) :
    Overlap (s.deal D) (s.deal D') (s.booth e) (s.port p) (s.port q) :=
  ⟨h.projects, ⟨h.left.scale, h.left.shift⟩, ⟨h.right.scale, h.right.shift⟩,
    h.within, h.eq⟩

lemma joint (h : Venue.Joint x z p q) :
    Venue.Joint (s.shrink x) (s.shrink z) (s.port p) (s.port q) :=
  fun f => h ((Pocket.ofLE d s.le).map f)

variable [GeneralizedBooleanAlgebra M]

private lemma lifts (h : D.Lifts) : (s.deal D).Lifts := by
  intro i w
  obtain ⟨b, hb⟩ := h i w
  exact ⟨⟨b.tgt, b.arrow⟩, hb.pos, hb.assembly⟩

lemma good {B : Bank S} (h : D.Good B) : (s.deal D).Good B where
  left := s.hall_good h.left
  right := s.hall_good h.right
  bot := h.bot
  sup := h.sup
  lifts := s.lifts h.lifts
  swap_lifts := s.lifts (D := D.swap) h.swap_lifts
  credit := h.credit
  left_complete := h.left_complete
  right_complete := h.right_complete
  closed := h.closed

end Pocketlet
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
