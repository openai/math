module

public import OAI.Yamabe.TorusCap.Hexagonal.Basic
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.ThreeTorus

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap
open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Plain derivative in the direction of the i-th frame vector `Hexagonal.e i`. -/
@[expose] def sliceDerivative (i : Fin 3) (u : Tor3 → E) (y : Tor3) : E :=
  diff u y (Hexagonal.e i)

end Yamabe.TorusCap

end

end

end OAI
