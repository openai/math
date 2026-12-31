module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.WinchKer
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveCompression.proved : HaveCompression := by
  have := HaveLevelScores.proved
  have := HaveSupply.proved
  have := Arith.ResolutionAPI.proved_false
  have := Transverse.BaseStrongAPI.proved
  have := Transverse.BaseStrongOpAPI.proved
  exact Shadow.Winch.haveCompression
