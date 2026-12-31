module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Peak Driver — vehicle

Isolates background wages, legacy and fee square comparisons.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall


namespace Arena.Appointment

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}

structure Vehicle (a : Appointment P) : Prop extends a.Insured where
  polish : P.Polish
  bond : v.m.Q.Bond P.edict v.bill
  squares {n} (d : Fin n → v.Yaw) : v.m.Q.Squares v.bill d → P.edict.apart d
  ward (k : v.Pick) : ∃ C, Ward v.st (P.office k).duo v.head C

end Arena.Appointment

class VehicleLaw : Prop where
  vehicle {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {x : Pod S B} {i : v.Ramp x} {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → v.m.IsRamp i.map → WharfLe x.wharf v.wharf →
    x.edict.head.Valid x.F → a.Warrant i → a.Vehicle ∧ v.Linked i P.bids
  platform {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {x : Pod S B} {i : v.Ramp x} {c : Caller x L} {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → v.m.IsRamp i.map → WharfLe x.wharf v.wharf →
    (∀ k, Arena.Escort (a.month k) i c) → Arena.Platform P i c

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
