module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Transmission
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem

/-!
# Peak Driver: assembling transmission
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall


theorem drive [serre : Serre.Available.{0}] [CastingLaw] [AxisLaw] [VehicleLaw]
    [GridLaw] [Upper.Theorem] : DriveLaw where
  platform := VehicleLaw.platform
  drive h issued ramp le vg warrant := by
    obtain ⟨vehicle, link⟩ := VehicleLaw.vehicle h ramp le vg warrant
    obtain ⟨renew, rise, cure⟩ := AxisLaw.rise h issued vehicle
    have ready := CastingLaw.ready h issued vehicle rise
    exact ⟨{
      toInsured := vehicle.toInsured
      polish := vehicle.polish
      rises := rise
      bond := {
        toBond := vehicle.bond
        squares := vehicle.squares
        cure := fun d z h => ⟨_, ready.sound, cure d z h⟩
      }
      rich := renew.rich vehicle.bond.basic (Upper.Theorem.good ready.sound)
    }, link⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
