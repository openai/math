module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ManyScalars
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ShadowClosureReservoir

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveManyScalars.proved : HaveManyScalars := by
  exact Shadow.Rollup.haveManyScalars Shadow.Rollup.reservoir
