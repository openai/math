module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarries
import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem PhaseCarriesAPI.proved : PhaseCarriesAPI := by
  exact @phaseCarries_of_apis HaveTapeSource.proved OptimizationAPI.proved
    TapeMap.CoreMapAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
