module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Replica

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ReplicaProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveReplica.proved : HaveReplica := by
  exact @HaveReplica.make Arith.EvalSimplex.proved DiagonalAPI.proved HaveDiagActual.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
