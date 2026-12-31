module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise

/-! Deploying visit and caliber. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Solo.Desk W]
  {D : Daylight S} {r : Reservoir} {c : Census}

lemma deployment (port : Port W D r c) :
    Deployment W c where
  equip A _ o a := by
    obtain ⟨_, h, cut, k, ok⟩ := (port A).ignition.fuel.issuer o a
    exact ⟨⟨_, k, cut, ok⟩, h⟩
  warrant A := (port A).warrant
  visit s H h :=
    ⟨⟨_, _, H, h, s.ready.viable.duty.actDeck_terminal s.ready.sub s.ready.cove.ne h,
      (port s.P.toDonor).warrant⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

