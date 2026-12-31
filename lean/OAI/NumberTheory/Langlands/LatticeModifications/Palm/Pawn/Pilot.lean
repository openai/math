module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Knit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-!
# Offices serving both sets of cells
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]
open _root_.CategoryTheory

section
variable {D Z ι : Type} {M : Machine I} [AddCommGroup D] [SmallCategory Z]
  (B : Playbill M D ι) (o : Office M D) (a : Abacus M D Z)

structure Prepared : Prop where
  sent : B.Sent o
  loaded : a.Loaded B (.id _)
  leased : a.Leased B (.id _) o

variable {B o a}

lemma Prepared.valuable (p : Prepared B o a) {v u}
    (l : (a.roll B).live v u) : Valuable B.edict.st B.edict.head (a.plate B v u) :=
  Lit.valuable p.sent.fluent.aboard.pad p.sent.fluent.heading (p.loaded.lit (x := v) l)

lemma Prepared.permanent [SwitchgearAPI] {L r} (k : B.Polished L r)
    (e : B.Exterior) (s : B.Sent o)
    {a : Ruler M D Z} (runs : a.Runs B.edict) :
    Prepared B o ⟨B.stamp,a⟩ :=
  let pl := Abacus.permanent_placed (g := .id B.seeds) k.toSetup runs
  ⟨s, ⟨k.toSetup,runs,_,pl⟩, SwitchgearAPI.leased s e k.toProduction runs pl⟩

end

abbrev desk (j) := (P.D j).office
abbrev port (_ : Pawn x U F m p) := m.station U F

namespace Spine

variable {P} (t : Spine P)

abbrev hReady := Prepared P.bill P.lamp t.cells
abbrev vReady (j) := Prepared (P.row j) (P.desk j) (t.cellsAt j)

structure Pilot (_ : P.Fits b n) : Prop where
  flat : t.hReady
  row : ∀ᶠ j in P.J.f, t.vReady j
  reckon : Reckons P.port (P.desk 0).lamp
  fold : Laminate P.J (m.station U F) P.k P.υ P.a P.A P.ε

variable {t}

lemma Tied.pilot [Service] [DepositLaw] [SwitchgearAPI]
    (h : P.Fits b n) (g : t.Tied) : t.Pilot h where
  fold := h.fold
  reckon := (h.fits 0).served.dawn.reg.reckons
  flat :=
    let s := h.large.life
    .permanent s.polished s.exterior s.sent g.flat.toRuns
  row := g.row.mono fun j l =>
    let s := (h.fits j).served
    .permanent s.polished s.exterior s.sent l.toRuns

namespace Pilot

variable {h : P.Fits b n} (H : t.Pilot h) {c : Cell t}
include H

lemma value (k : c.On) : Valuable P.warp.st P.warp.head c.sheet :=
  H.flat.valuable k.1

lemma rules (k : c.On) : P.lamp.Rules P.warp.st c.sheet :=
  H.flat.sent.laws.rules (H.value k)

lemma row_value (k : c.On) (d) :
    ∀ᶠ j in P.J.f, Valuable P.port (P.rows j).head (c.atRow d j) := by
  filter_upwards [H.row,k.late h d] with j r l using r.valuable l

lemma row_rules (k : c.On) (d) :
    ∀ᶠ j in P.J.f, (P.desk j).Rules P.port (c.atRow d j) := by
  filter_upwards [H.row,H.row_value k d] with j r w using r.sent.laws.rules w

end Pilot
end Spine
end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
