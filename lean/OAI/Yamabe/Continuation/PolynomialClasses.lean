module

public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OAI

namespace Yamabe.Continuation.RationalCohomology

/-- Topological sphere of dimension `n` in Euclidean space. -/
public abbrev sphereEucl (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)

end Yamabe.Continuation.RationalCohomology

end OAI
