module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Install

/-!
# Single-appointment tour service
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [W.Installed]

lemma Donor.pol (D : Donor W) : D.act.Polished :=
  ⟨(W.brightAll ..).full, (W.fit ..).back⟩

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable (W)

/-- Policy. -/
class Desk : Prop where
  selfService (D : Donor W) : D.SelfService
  duty {P : Pulp W} : P.Viable → P.Duty P.pol

variable {W}
variable [Desk W]

lemma Pulp.Viable.duty {P : Pulp W} (v : P.Viable) : P.Duty P.pol := Desk.duty v

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
