module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Treasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Month
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vacancy

/-!
# Appointment law

Calibrate with a feather and barometric pricing. Given a good frame
and permits for sales (each a tiler), we can make a **single**
appointment over these prices, with issuance and escorts for all
ramps whose unary prices match.

This API wraps the downstream end of Ministry, including legacy duty
conditions pertaining to the appointment (not gift authority on the
caller itself such as its own noon).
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
variable (Q : Floor v.wheel h e) (paint : Worth.Paint S v.wheel)
  (f : Frame Ω v.turret) (θ : e.O.Prices v.m.Q) (u : v.Pick → e.O.Sale) (n : ℕ)

/-- Term sheet: arena and price calibration. -/
structure Terms : Prop where
  basic : v.wharf.Basic
  ahead : 0 < v.wheel.batch
  panels : Nonempty S.clock.Panel
  lanes : v.m.HasLanes
  dim : 2 * S.clock.totalDim ≤ n
  calibrated : ∃ g : Feather s v.F, paint = g.paint ∧ e.Barometric v.m g θ
  frame : f.Good
  budget : f.Bounded
  permit (k) : Q.Permits paint f k (u k)
  tiler (k) : (θ.reprice (u k)).Tiler

/-- Appointment outcome including the import requirements. -/
structure Appoints : Prop where
  valid : (Q.appointment paint f θ u).Valid n
  issued : (Q.appointment paint f θ u).Issued
  escort {x : Pod B M} {π : e.P.O.Prices x.P} {d c} {i : v.Ramp x} :
    e.Ventures v.m θ π i.map d → x.edict.head.Valid x.F → Q.Reins π d c →
    ∀ k, Arena.Escort ((Q.appointment paint f θ u).month k) i c
  vacancy {x : Pod B M} {π : e.P.O.Prices x.P} {d c} :
    Q.Reins π d c → x.edict.st.s = v.wheel.s → VacancyLift x.edict.st v.wheel L

variable {Q paint f θ u n}

lemma Appoints.warrant (ok : Q.Appoints paint f θ u n)
    {x : Pod B M} {π : e.P.O.Prices x.P} {d c} {i : v.Ramp x}
    (ven : e.Ventures v.m θ π i.map d) (valid : x.edict.head.Valid x.F)
    (user : Q.Reins π d c) (scale : x.edict.st.s = v.wheel.s)
    (adj : x.edict.st.Adjusted) (calls : c.Calls v.mask) (noon : c.Noon) :
    (Q.appointment paint f θ u).Warrant i :=
  ⟨adj, ok.vacancy user scale, c, calls, noon, ok.escort ven valid user⟩

end Floor

class AppointsKit : Prop where
  appoints {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
    {r : Roster} {B : Wall.Shape r} {v : Arena B M}
    [Serre.Available.{0}] {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
    {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {u : v.Pick → e.O.Sale}
    {n : ℕ} {offers : e.O.Sale → Prop} {allows : Province l → Prop} :
    Q.Receives paint offers allows → Q.Terms paint f θ u n → Q.Appoints paint f θ u n

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
