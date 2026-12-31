module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMotor
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleBlank
import OAI.NumberTheory.Langlands.LatticeModifications.VehicleSchedule
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleBeam

/-!
# Peak vehicle: motion

Legacy convoy orders by cases: solar, blank or schedule.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

namespace Passenger

variable [Bakery.Kit] (h : Passenger a i c)
variable {n : ℕ} {φ : Entry I x.P.Yaw} {m : Motion v.machine n}
include h

private lemma sun
    (e : ∀ᶠ t in v.U.f, ∃ q, LayerLift i t m q ∧
      Sun.MotionOrder x.edict.st.U c.rays φ q) :
    P.bids.motion ((v.legacy i).entry φ) m := by
  obtain ⟨_,_,_,ord⟩ := e.exists
  cases ord with
  | ray f d _ kill ray _ =>
    refine (h.emits ray).pulse m (up h.wharf (e.mono fun t ⟨q,eq,o⟩ => ?_))
    cases o with
    | ray g _ _ _ ray' move =>
      obtain rfl := h.noon.unique ray ray'
      exact eq.congr move

lemma motion [OpenWater] (d : Convoy B x.P.Yaw n) (can : x.edict.loom.Candidate d)
    (m : Motion v.machine n) (sel : ((v.legacy i).convoy d).Selects v.st.U m) :
    P.bids.motion ((v.legacy i).entry d.fee) m := by
  have e : ∀ᶠ t in v.U.f, ∃ q, LayerLift i t m q ∧
      (Blank x.edict.st (c.office v.mask) d.fee q ∨
      (c.schedule.orders x.edict.st).motion d.fee q ∨
      Sun.MotionOrder x.edict.st.U c.rays d.fee q) :=
    (h.layers can sel).mono fun _ ⟨q,eq,o⟩ => ⟨q,eq,h.calls.motion o⟩
  have room := h.footroom can sel
  simp only [and_or_left, exists_or, UFrame.f, Ultrafilter.eventually_or] at e
  rcases e with b|sch|ray
  · exact h.blank room b
  · exact h.schedule room sch
  · exact h.sun ray

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
