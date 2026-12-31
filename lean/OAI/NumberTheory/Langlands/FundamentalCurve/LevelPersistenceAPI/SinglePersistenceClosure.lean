module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
import OAI.NumberTheory.Langlands.FundamentalCurve.SinglePersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarriesClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem LevelPersistenceAPI.proved : LevelPersistenceAPI := by
  exact @levelPersistence_of_apis Arith.HaveCanSpec.proved Arith.HaveTiltTrick.proved
    TapeMap.PhaseAPI.proved PhaseCarriesAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
