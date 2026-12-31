module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Receipts
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.TransmissionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.AxisProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.FuelProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.FlameProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.HeatProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CastingProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CurrentProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SpringProof

/-!
# Peak Driver assembled

P4 `peak:tester`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge

/-- Compile the Peak Drive API from other blocks. -/
theorem driver [Serre.Available.{0}] [VehicleLaw]
    [Bakery.Kit] [Bakery.Receipts] [WageKit]
    [HarborCore] [BidLaw] [WheelLaw] [BurstLaw] [GridLaw] [Upper.Theorem] : DriveLaw :=
  have := heat
  have := flame
  have := fuel
  have := axis
  have := spring
  have := current
  have := casting
  drive

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
