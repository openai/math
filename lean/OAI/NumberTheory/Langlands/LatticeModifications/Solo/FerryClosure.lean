module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.FerryLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent

import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MileageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Spring.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.RideLaw.RideProof
import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure

/-! # Ferry closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Pair Illum Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.motionKit bareDepotLaw Spring.canvas Spring.cast PIT.Rollout.tools
  DayLaw.proved RideLaw.proved

open scoped ArithmeticShtukas.MotionKit

public theorem ferry (W : Palace S) [W.Excellent] : Ferry W := by
  have := Morning.proved W
  have := Morning.neutralLengths (W := W)
  have : InvitationLaw :=
    ⟨fun join => ⟨Calibration.PanelLitAPI.proved join, Calibration.local_closed join⟩⟩
  exact ferryCrossing haveMileage CurtainLaw.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
