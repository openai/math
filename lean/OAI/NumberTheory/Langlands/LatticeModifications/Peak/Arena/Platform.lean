module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Escort

/-!
# Platform

A caller provides annual button authorization. Given scheduled steps
on the Wheel (through that unary program), each Picker funds their
motion into the Peak program.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

abbrev liftBattery (v : Arena S B) (E : Battery B) : Battery v.machine := fun y => E y.2

@[instance_reducible] def liftStep (v : Arena S B) {Y} {E : Battery B} (f : StepOp Y E) :
    StepOp (Y ∘ Prod.snd) (v.liftBattery E) := fun y => f y.2

def Platform {x : Pod S B} (P : v.Envelope L) (i : v.Ramp x) (c : Caller x L) :=
  ∀ {n : ℕ} (fee : Entry I x.P.Yaw) {Y : Fin n → I → Tokens} {E : Battery B}
      (f : ∀ j, StepOp (Y j) E),
    Schedule.SetUp x.edict.st fee Y E → c.schedule.admits fee f → ∀ k,
    RunsFee v.st v.st.Open (P.office k).duo v.head fee.width ((v.legacy i).yaw fee.yaw)
      (fun j => Op.ofStep (v.liftStep (f j)))

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
