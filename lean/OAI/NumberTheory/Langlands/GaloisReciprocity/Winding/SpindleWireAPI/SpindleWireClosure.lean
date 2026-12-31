module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWire
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWireProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob

/-!
# Closure for SpindleWireAPI
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

theorem SpindleWireAPI.proved : SpindleWireAPI := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := haveHorizonFrob
  exact spindleWireAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
