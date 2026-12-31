module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vacancy
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Insurance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich

/-!
# Peak driver

Requested appointment compilation. The Legacy and fee output
needs an on-ramp; in the applications we have two. Also include
the unary-platform result with a specified caller (with fewer
premises on issuance).

This is T0: no Till or price conclusions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall

namespace Arena

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {x : Pod S B}

abbrev bill (v : Arena S B) := v.m.bill v.U

namespace Appointment
variable (a : Appointment P)

/-- Drive inputs Stage A. With issuance and a warrant will suffice. -/
structure Ground (n : ℕ) : Prop extends a.Valid n where
  extra : 1 < v.wheel.pad
  lanes : v.m.HasLanes

/-- Full activation output. -/
structure Engine (n : ℕ) : Prop extends a.Insured where
  polish : P.Polish
  rises : P.edict.Rise
  bond : v.m.Q.FullBond P.edict v.bill
  rich : P.edict.program.test.Rich n

end Appointment
end Arena

class DriveLaw : Prop where
  drive {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {x : Pod S B} {i : v.Ramp x} {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → a.Issued → v.m.IsRamp i.map → WharfLe x.wharf v.wharf →
    x.edict.head.Valid x.F → a.Warrant i → a.Engine n ∧ v.Linked i P.bids
  platform {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {x : Pod S B} {i : v.Ramp x} {c : Caller x L} {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → v.m.IsRamp i.map → WharfLe x.wharf v.wharf →
    (∀ k, Arena.Escort (a.month k) i c) → Arena.Platform P i c

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
