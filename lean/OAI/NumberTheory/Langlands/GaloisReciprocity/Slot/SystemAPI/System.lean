module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.InverseAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.InverseBuild
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportClosure
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CompareAPI.Compare
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Stability
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.ProductAPI.Product

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith FundamentalCurve

attribute [local instance]
  Base.haveHome
  EvalSimplex.proved ReversalAPI.proved HaveTiltTrick.proved
  Fuse.CompareAPI.proved Fuse.FaceAPI.proved Fuse.StabilityAPI.proved Fuse.ProductAPI.proved
  DiagonalAPI.proved GoodModelAPI.proved ETape.TransportAPI.proved

theorem SystemAPI.proved : SystemAPI := by
  exact systemAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
