module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
import OAI.NumberTheory.Langlands.FundamentalCurve.MeshVia
import OAI.Analysis.Langlands.Energy.MeshAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Analysis.Langlands

public theorem haveMesh : HaveMesh := by
  exact @haveMesh_of enoughLocal _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.waveTheory Energy.meshAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
