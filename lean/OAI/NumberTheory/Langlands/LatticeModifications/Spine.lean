module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.LatticeModifications.HeadlinerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Vestibule.AtriumBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.Transverse.FlagAPI.FlagClosure
import OAI.NumberTheory.Langlands.Slots.SlotsPack
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FabricAPI.FabricClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.LatticeModifications.AirportClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StageAPI.Finish
import OAI.NumberTheory.Langlands.LatticeModifications.AtriumAssemble

/-! # An installation on every base -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F]
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

theorem Vestibule.extend {S : FieldSetup F} (W : Vestibule S) [W.B.Valid]
    (h : W.f.Headliner) :
    ∃ V : Palace S, V.toVestibule = W ∧ V.Excellent := by
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  have := Transverse.FlagAPI.proved
  have : Slots.Kit.{0, 0} := Slots.kit
  have := Foundry.FabricAPI.proved
  have := RichAPI.proved
  have := NeutralEchoAPI.proved
  have := airportAPI
  have := Festival.voucherAPI
  have := EvalRank.proved
  have := Rates.Close.agencyAPI
  have : Rates.StageAPI.{0} := Rates.StageAPI.closed
  exact W.opening h

theorem Palace.exists_excellent (S : FieldSetup F) (B : Base) [B.Valid] (P : PlaceTower) :
    ∃ W : Palace S, W.B = B ∧ W.P = P ∧ W.Excellent := by
  have := haveGroupingKit
  have := SlopeTensor.proved B.R
  have := headlinerAPI
  obtain ⟨W, rfl, rfl, _, h⟩ := Vestibule.seed_world S B P
  obtain ⟨V, rfl, hv⟩ := W.extend h
  exact ⟨V, rfl, rfl, hv⟩

end OAI.NumberTheory.Langlands.LatticeModifications
