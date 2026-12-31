module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Month
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Funded
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid

/-!
# Holding a month

Work at one month before combining into a full appointment.
This file covers the month's calibration facts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}


namespace Floor

abbrev rate (θ : e.O.Prices v.m.Q) (d : v.m.Q.Yaw) : e.O.Fee :=
  θ.read (v.m.Q.costs.cost (qr d))

structure Holding (Q : Floor v.wheel h e) (paint : Worth.Paint S v.wheel)
    (f : Frame Ω v.turret) (θ : e.O.Prices v.m.Q) (k : v.Pick) (u : e.O.Sale) : Prop where
  paid : Q.Paid
  operating : Q.Operating
  stable : Q.Stable
  frame : f.Good
  panels : Nonempty S.clock.Panel
  lanes : v.m.HasLanes
  calibrated : ∃ g : Feather s v.F, paint = g.paint ∧ e.Barometric v.m g θ
  tiler : (θ.reprice u).Tiler
  profit : (f.leaf e paint k).Profit Q u
  inherits : Q.Inherits (f.leaf e paint k) u

namespace Holding
variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable (a : Q.Holding paint f θ k u)

include a

lemma mount : v.m.Good :=
  a.calibrated.elim fun _ h => h.2.mount

lemma pigment (z) : paint z = θ.pigment (v.m.nominal z) := by
  obtain ⟨_,rfl,p⟩ := a.calibrated
  exact (p.paint z).symm


lemma wide {w} (p : v.m.Room w) : u.reprice.wide (θ.pigment w) :=
  a.calibrated.elim fun _ h => h.2.wide p.1 p.pos

lemma rate_valid (d) : e.O.Valid (rate θ d) :=
  ⟨a.tiler.mem _, fun h => (h a.paid.eagle.credit).elim⟩

lemma rate_live {x d} (p : v.head.live x d) :
    u.reprice.Live (paint (v.wheel.here x, Drift.limitHom _ d.1.drift)) (rate θ d.2) := by
  let z := qr (v.head.label x d)
  have s : v.m.Q.Silver z := a.mount.silver p.2
  have fits : (θ.reprice u).Fits z :=
    ⟨a.wide (a.mount.zone p).room, fun _ => s.2.1, s.2.2⟩
  have w : v.m.nominal (v.wheel.here x, Drift.limitHom _ d.1.drift) = v.m.Q.width z := by
    rw [Sway.limit_drift]
    exact v.m.nominal_qr _ _
  rw [a.pigment, w]
  exact a.tiler.toGood.live fits

omit a [Field F] [NumberField F] in
lemma aperture {x d} (p : v.m.zone x (U := v.U) d) :
    0 < Drift.limitHom _ d.1.drift := by
  rw [Sway.limit_drift]
  exact Rat.cast_pos.mpr p.pos

end Holding
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
