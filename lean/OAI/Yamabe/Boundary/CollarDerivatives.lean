module
public import OAI.Yamabe.Boundary.JetCylinder
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
# Product directional derivatives for torus collars
-/

namespace Yamabe.Boundary

noncomputable section
@[expose] public section
open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normal derivative on the given side. -/
def dn (s : Side) (f : TorusCylinder → E) (z : TorusCylinder) : E :=
  diffWithin f (slab s) z (1,0)

/-- Tangential derivative along a constant vector on the torus. -/
def dt (s : Side) (f : TorusCylinder → E) (v : Fin 3 → ℝ) (z : TorusCylinder) : E :=
  diffWithin f (slab s) z (0,v)

end

end

end Yamabe.Boundary

end OAI
