module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.GeometryProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Geometry closure. -/
public theorem VolumeGeometry.proved : VolumeGeometry := by
  let := KernelAPI.proved
  let := FocusSlopeAPI.proved
  let := ChargeTensorAPI.proved
  exact VTape.geometry

end OAI.NumberTheory.Langlands.FundamentalCurve
