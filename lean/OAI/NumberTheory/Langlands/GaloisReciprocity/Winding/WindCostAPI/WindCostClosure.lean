module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCostProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.NarrowProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.TollProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.SensorAPI.SensorClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindPayAPI.WindPayClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWireAPI.SpindleWireClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WireMatch.WireMatchClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiffAPI.KernelDiffClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfAPI.ShelfClosure

import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Closure for WindCostAPI
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands ArithmeticIntersections

theorem WindCostAPI.proved : WindCostAPI := by
  have := ShelfAPI.proved
  have := Digit.api
  have := Passive.SensorAPI.proved
  have := LMS.jTheory.{0}
  have := EN.emCoreTheorem
  have := tollAPI
  have := narrowAPI
  have := WindPayAPI.proved
  have := SpindleWireAPI.proved
  have := KernelDiffAPI.proved
  have := PNT.pDiffLaws
  have := ZpMatRep.redBounds
  have := Mixed.ColorTheory.proved
  have := Arith.HaveTiltTrick.proved
  have := Arith.haveGroupingKit
  exact windCostAPI WireMatch.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
