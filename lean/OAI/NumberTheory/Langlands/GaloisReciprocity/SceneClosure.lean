module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneAssemble
import OAI.Analysis.Langlands.Energy.GeometryAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMeshClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Analysis.Langlands ArithmeticIntersections FundamentalCurve

public theorem haveScene : HaveScene := by
  let := enoughLocal
  have h : HaveRestoration := HaveRestoration.proved
  exact @haveScene_of Arith.HaveTiltTrick.proved HaveTapeTransfer.proved
    modesTheory tinyTheory waveTheory inferInstance haveMesh
    Energy.geometryAPI inferInstance inferInstance h EnoughLocal.artinBound

end OAI.NumberTheory.Langlands.GaloisReciprocity
