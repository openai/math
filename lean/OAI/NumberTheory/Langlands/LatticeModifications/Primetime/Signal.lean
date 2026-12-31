module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Screenplay
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Sash
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Turning on the signal

Given baton choices at epochs (including the guarantee for XP on the
rerun-flat years when lit), roll them into one that will be paid on both
tracks: the full flat unary Era and also in the preview tests at epochs.

Two levels of descent: for bare, go straight to the rerun `(e,d)`. For XP,
relay from the medium era at each epoch e. Here we need Peer on that
medium era to convert a single test at its inputs into the movement claim.
Then relay from that era without looking inside it anymore.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

private theorem paid_quiet {I : Type} {M : Machine I} {s : Station I} {l : Baton M}
    {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E} {w}
    (h : l.Paid s w f) : PIT.Quiet s Y :=
  fun j => (h.steps j).mono fun _ hs => hs.plain

variable {C : Calendar}

abbrev Roll (C : Calendar) := ∀ e : C.E, ℕ → Baton (C.M e)

def broadcast (l : Roll C) : Baton C.machine :=
  fun i => (l i.1.1 i.1.2).allows i.2

variable {u : Promoter C.viewer} {v : ∀ e, Promoter (C.v e)} {w : Qty} {r : ℚ}
  {n : ℕ} {Y : Fin n → C.Year → Tokens} {E : Battery C.machine}
  {f : ∀ j, StepOp (Y j) E} {l : Roll C}

namespace Signal

private lemma sash (l : Roll C) :
    Quest.Sash C.byRow (broadcast l) (fun j => l j.1 j.2) := fun _ _ => rfl

variable (h : Signal u v w r)
include h

private theorem row : C.byRow.Holds u.s.U := by
  rw [h.same]
  exact C.row_holds

theorem paid
    (pay : (broadcast l).Paid u.s w f) :
    ∀ᶠ j in C.frame.f, (l j.1 j.2).Paid (v j.1).s w (C.byRow.steps f j) := by
  filter_upwards [h.station, (sash l).paid h.row pay] with j he p
  rwa [he] at p

omit h in
private theorem bare_row (F : Face) (j : C.Row) :
    C.byRow.duplex (bareOffice F C.viewer).duo j =
      (bareOffice F (C.v j.1)).duo := by
  unfold Woof.duplex bareOffice
  dsimp only
  congr 1
  funext a b
  cases b <;> rfl

variable (offer : ∀ᶠ e in C.V.f, (v e).Offers (C.J e) w r (l e))
include offer

private theorem stock : (broadcast l).Stock u.s w := by
  have st : ∀ᶠ j in C.frame.f, (l j.1 j.2).Stock (v j.1).s w :=
    C.V.eventually_bind.mpr (offer.mono fun _ h => h.stock)
  apply (sash l).stock h.row
  filter_upwards [h.station, st] with j he g
  rw [he]
  exact g

private theorem run_bare
    (zero : r = 0) (hn : u.d < n) (pay : (broadcast l).Paid u.s w f) :
    RunsFee u.s u.s.Open (bareOffice u.s.F C.viewer).duo (bareHead u.s.F) w 0
      (fun j => Op.ofStep (f j)) := by
  refine Quest.relay h.row h.adjusted (h.bare zero).1 (h.bare zero).2
    (sash l) pay (paid_quiet pay) ?_
  apply C.V.eventually_bind.mpr
  filter_upwards [offer, h.promo, C.V.eventually_bind.mp h.station] with e ho step he
  filter_upwards [he, ho.bare zero] with d eqn row
  have ef : u.s.F = (v e).s.F := congrArg Station.F eqn
  rw [bare_row, eqn, ef]
  exact fun p _ => row (lt_of_le_of_lt step.1 hn) p

private theorem run_lit
    (lit : u.lights) (hn : u.d < n) (pay : (broadcast l).Paid u.s w f) :
    RunsFee u.s u.s.Open (along u.s.F u.aperture u.torches) u.head w r
      (fun j => Op.ofStep (f j)) := by
  have hw : C.byEpoch.Holds u.s.U := h.same.symm ▸ C.epoch_holds
  have setup : Schedule.SetUp u.s ⟨w,fun _ => w,r⟩ Y E := by
    obtain ⟨a,b,c,d,e,g⟩ := pay.setup; exact ⟨a,b,c,d,e,g⟩
  refine (((h.lit lit).2.fixed_iff h.adjusted (h.lit lit).1 setup).mp
    (hw.footlights h.adjusted.pad ?_)).2
  filter_upwards [offer, h.promo, h.towers lit, C.V.eventually_bind.mp (h.paid pay)]
    with e ho step tw paid
  obtain ⟨on,peer,st,ap,face⟩ := tw
  have ef : u.s.F = (v e).s.F := congrArg Station.F st
  rw [st, face, Promoter.head, ef, ap]
  let t (d : ℕ) : Stride (C.M e) n :=
    ⟨fun _ => w, _, _, C.byRow.steps f ⟨e,d⟩⟩
  obtain ⟨valid,test⟩ := ho.flat on (lt_of_le_of_lt step.1 hn) t
    (paid.mono fun _ p => ⟨rfl,p⟩)
  have run := (peer.runs _ valid.setup valid.quiet).mpr test
  exact run.fixed valid.quiet

theorem rounds : Broadcast u w r (broadcast l) where
  stock := h.stock offer
  bare z _ hn := h.run_bare offer z hn
  active lit _ hn := h.run_lit offer lit hn

end Signal

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
