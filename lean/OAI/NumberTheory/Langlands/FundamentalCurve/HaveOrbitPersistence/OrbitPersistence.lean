module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitPersistence
import OAI.NumberTheory.Langlands.PersistenceAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.SpectrumPersistenceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactPersistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveRestoration.proved SpectrumPersistenceAPI.proved compactPersistenceAPI EvalMPAPI.proved
  EvalPointKit.proved

public theorem HaveOrbitPersistence.proved : HaveOrbitPersistence := by
  refine { persists := ?_ }
  intro B B' _ _ T _ _ m h hp
  have := T.map_valid h hp
  exact T.orbitPersistence h hp

end OAI.NumberTheory.Langlands.FundamentalCurve
