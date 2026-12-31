module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelPersistenceAPI.SinglePersistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceFull
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem TowerPersistenceAPI.proved : TowerPersistenceAPI := by
  exact @towerPersistence_of_apis TapeMap.DescentAPI.proved LevelPersistenceAPI.proved
    Arith.HaveCanSpec.proved Arith.HaveTiltTrick.proved Arith.EvalMPAPI.proved

public theorem PersistenceAPI.proved : PersistenceAPI := by
  exact @persistence_of_apis LevelPersistenceAPI.proved TowerPersistenceAPI.proved
    TowerCompletionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
