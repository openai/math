module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleBeam

/-!
# Vehicle shots

Either a caller shot goes through a mixed invoice (the lifted
receipts can be used literally), or it is a solar shot.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

namespace Passenger
variable [Bakery.Kit] (h : Passenger a i c)
include h

lemma shot {b p f} (ok : x.edict.program.ok p) (fire : x.orders.fired b p f) :
    P.bids.fired b ((v.legacy i).sheet p) ((v.legacy i).act f) := by
  rcases h.calls.shot fire with ⟨fee,r,valid,t⟩ | sun
  · intro k
    let r' : Receipts v.machine ((v.legacy i).sheet p).box :=
      fun y j => ⟨(r y.2 j).root, (r y.2 j).rest, (r y.2 j).fee⟩
    refine (h.harbor k).invoice (r := r') (h.invoice k ok fee b) ?_ ?_
    · exact ((snd h.wharf).eventually valid).mono fun _ u j =>
        ⟨(u j).principal, (u j).rest, (u j).mint⟩
    · exact (snd h.wharf).eventually t
  · cases sun with
    | block z d e =>
      change P.bids.fired true ⟨_,(v.legacy i).entry 0⟩ _
      rw [map_zero]
      exact (h.emits e).kill rfl

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
