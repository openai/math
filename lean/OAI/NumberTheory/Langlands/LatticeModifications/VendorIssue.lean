module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Sync
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour.Print

/-!
# Issuing tickets
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Dust Supply Vendor Filter Emission

namespace Costume.Tour

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) (U : UFrame I)
variable {U g}

lemma shine_chrome {ζ : E.Glaze} (h : x.Shiny ζ) {a : S.Record}
    (s : a.Sound) (v : x.View) {D} (hd : D = a.tray) :
    Chrome ζ (folio D x a).d (x.eye v).eval := by
  subst D
  exact chrome h s v

variable [Serre.Available.{0}] [ChartKit] {a : S.Record} {b : T.Records}

lemma Open.stub (o : g.Open U) (s : g.Admits U a b) (t : g.wind.Tunnel U) :
    ∃ F : Foot ((x.year v).rod a) U ((y.years w).rod b), g.Stub F := by
  obtain ⟨ζ, sx, sy⟩ := o.shine
  have c : Corresponds t.src (folio a.tray x a) (fun i => folio a.tray (y i) (b i)) ζ :=
    { dataMatch := {
        closed := t.closed
        old := chrome sx s.sound v
        later := (sy.and s.reaches).mono fun _ ⟨si, hi, he⟩ => shine_chrome si hi _ he
        pi := fun h => (t.tracks_iff ..).mp (o.reads s _ h)
        cob := fun h => (t.tracks_iff ..).mp (o.signs s _ h) }
      old := folio_sound sx.toReady s.sound rfl
      later := (sy.and s.reaches).mono fun _ ⟨si, hi, he⟩ => folio_sound si.toReady hi he }
  obtain ⟨r⟩ := c.sync
  refine ⟨⟨t.lens, t.src, r.grade⟩, {
    admits := s
    one := t.one
    closed := t.closed
    spine := ⟨t.core, t.square, t.rel_iff⟩
    free := fun d hd => t.issues₂ (o.fidelity d hd) hd
    issues₂ := t.issues₂
    tracks_iff := t.tracks_iff
    bill := ?_
    deposit := r.deposit
    withdraw := r.withdraw
    retract := c.old.retract
    retract' := fun u => c.later.mono fun _ hi => hi.retract u }⟩
  intro A h p
  rw [← billAt_self]
  exact r.bill h p

end Costume.Tour

public theorem ticketKit_of [VendorKit] [ChartKit] : TicketKit where
  issue g U o := by
    obtain ⟨t⟩ := VendorKit.tunnel g.wind U o.valid o.fidelity
    exact Costume.Tour.print_of_supply o (fun _ _ s => o.stub s t)

end OAI.NumberTheory.Langlands.LatticeModifications
