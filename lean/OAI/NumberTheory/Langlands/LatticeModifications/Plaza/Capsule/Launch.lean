module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Oven
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Capsule via activation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable [Atrise.RectorAPI] [Morning W] [W.Installed]
  [Thermostat W] [Solo.Desk W] [Gusts W]
  [Permafrost.Press] [DG.Db.Law]
  {r : Reservoir} {D : Daylight S}

theorem launch {j : Census} (port : Port W D r j)
    (broker : Stay.Commission W r D) (oven : Sponge.OvenPress W D) :
    Capsule W r D where
  opens _ hp t := hp.opens t
  loft _ _ _ s clear := ⟨_, port.rankLoft s.viable s.range_a clear⟩
  issued _ _ _ _ h cx yes up := Permafrost.Press.issued <|
    h.activated cx yes up port broker (oven h.scene h.bond h.fair.rainbow)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule
