module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WarmAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WarmAtlas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.Wire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

public theorem WarmAPI.proved : WarmAPI := by
  exact @warm_aux Arith.EvalSimplex.proved Arith.haveGroupingKit
    HaveTapeWire.proved Arith.HaveCanSpec.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
