module

public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Manifolds.Orientation.Standard

namespace OAI

/-! The orientation induced by a solder field. -/

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds
open Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- A solder field induces an orientation by pulling back
the standard orientation. -/
def Solder.orient (θ : Solder X (Rn d)) : Orientation X :=
  Orientation.ofCLM (LinearOrientation.coordinateOrientation d) θ

end Yamabe.Manifolds

end

end

end OAI
