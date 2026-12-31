module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMotor
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleScalar
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleSquare
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Passenger.VehicleShot
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Passenger.VehicleMotion

/-!
# Peak vehicle

Build the legacy vehicle from annual geometry, caller escort
and harbor licenses.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

open scoped NNRat

lemma Passenger.bond [Bakery.Kit] (h : Passenger a i c) : v.m.Q.Bond P.edict v.bill := by
  obtain ⟨K, em⟩ := h.emits_levels
  have ok (z : Sun v.machine) : P.edict.guard.OK P.edict.st.U z.shot :=
    Eventually.of_forall fun _ _ _ _ => trivial
  refine ⟨h.good.healthy, h.basic, v.m.accord _, ?_, ?_⟩
  · intro p hp
    obtain ⟨z,_,e,_⟩ := em p hp
    exact ⟨z, ok z, e.pulse, by simp⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt (max 0 K)
    have np := lt_of_le_of_lt (le_max_left ..) hn
    obtain ⟨z,k,e,g⟩ := em n (by exact_mod_cast np)
    have : k = true := g (by
      rw [NNRat.coe_natCast]
      exact le_trans (le_max_right ..) hn.le)
    subst k
    rw [Nat.cast_smul_eq_nsmul] at e
    exact ⟨n, by exact_mod_cast np, z, ok z, e⟩

lemma vehicleProof [Bakery.Kit] [HarborCore] [OpenWater] : VehicleLaw where
  vehicle {_ _ _ _ _ _ _ _ i _ a} ground ramp wharf heading warrant := by
    obtain ⟨adjusted,vacancy,c,calls,noon,escort⟩ := warrant
    have h : Passenger a i c :=
      ⟨motor_year ground.toValid ground.lanes,
        ramp,wharf,heading,adjusted,vacancy,calls,noon,escort⟩
    exact ⟨⟨h.insured, h.polish, h.bond, h.squares, h.ward⟩,
      linked ramp wharf h.shot h.apart h.motion⟩
  platform ground ramp wharf escort :=
    platform ground.lanes ground.toValid ramp wharf escort
      (motor_year ground.toValid ground.lanes).harbor

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
