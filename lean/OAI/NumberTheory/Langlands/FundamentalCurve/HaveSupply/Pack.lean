module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ShadowClosureReservoir
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Supply
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.ConsoleClose
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveSupply.proved : HaveSupply := by
  let := Shadow.haveConsole
  let := HaveLevelScores.proved
  let := Transverse.BaseStrongAPI.proved
  apply Shadow.Rollup.haveSupply
  exact fun B _ _ => Shadow.Rollup.reservoir B
