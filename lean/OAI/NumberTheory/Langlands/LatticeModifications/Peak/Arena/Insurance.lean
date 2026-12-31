module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon

/-!
# Quotation at a live Peak width

These are consequences of a valid appointment, to be shown in the Peak
engine.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Lab

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

def Month.premium (m : Month P k) (x : Col → ℚ) (a : v.Yaw) : ℝ :=
  m.q.rate * (m.q.W * m.O.gross (m.price.pigment (qr (v.m.Q.width (v.head.label x a)))))

structure Appointment.Insured (a : Appointment P) : Prop where
  reckon (k : v.Pick) : Reckons v.st (P.lamp k)
  quote (k : v.Pick) {x b} : v.head.live x b →
    (P.office k).duo.Quote v.st x b ((a.month k).premium x b)

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
