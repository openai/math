module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canopy
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.All
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Audits
import OAI.Analysis.Langlands.Energy.GeometryAPIClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Analysis.Langlands ArithmeticIntersections

public theorem haveLeaf : HaveLeaf := by
  let := haveScene
  let := Energy.sizedAPI
  let := Arith.HaveCanSpec.proved
  let := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughLocal
  let := waveTheory
  let := Arith.EvalRank.proved
  exact Leaf.haveLeaf_of (fun B _ _ => Leaf.audited B.R)

end OAI.NumberTheory.Langlands.GaloisReciprocity
