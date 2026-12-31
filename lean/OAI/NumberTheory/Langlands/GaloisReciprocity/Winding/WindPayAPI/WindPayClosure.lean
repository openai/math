module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindPayProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GraphZeroAPI.GraphZeroClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.ShadeProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.SpreadProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.WellProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.SheetProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.DriveProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.ColorProof

import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI.SlotLossClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.SensorAPI.SensorClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit.ReadKitClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
# Closure for WindPayAPI
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands ArithmeticIntersections

theorem WindPayAPI.proved : WindPayAPI := by
  have := boxBranchAPI
  have := Rack.natTransferWorks
  have := Arith.haveGroupingKit
  have := localContactSum
  have := Price.SlotLossAPI.proved
  have := Passive.SensorAPI.proved
  have := Digit.api

  have := Disk.shade
  have := Disk.spread
  have := Disk.well
  have := Disk.sheetAPI
  have := Disk.driveAPI
  have := Disk.colorAPI
  have := Disk.diskAPI

  have := GraphZeroAPI.proved
  have := Arith.EvalRank.proved
  have := Arith.ReadKit.proved
  have := LMS.jTheory.{0}
  exact windPayAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
