module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Proof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.SeedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamilyAPI.DiagonalFamilyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure

/-! # Simulation closure -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open ArithmeticIntersections

public theorem API.proved : API := by
  have := Arith.LimitsAPI.proved
  have := Arith.DiagonalFamilyAPI.proved
  have := Elim.seedAPI
  have := Arith.ECRetAPI.proved
  exact API.resolve

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
