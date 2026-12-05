module

public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorBasic
public import OAI.Yamabe.TorusCap.ChamberDegree.RowFlagConditions

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole Yamabe.TorusCap.Chambers

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData

variable (e : ExteriorData)

def flagSol (c : Chamber) (t : TorusAngles) : Set e.i.Configurations :=
  {x | x ∈ e.U t ∧ e.i.equationWithTrace (flagRow c t) x = 0}

/-- Relative (absolute) count with a flag row, defined if index zero and orientable.
Used for t in the closed chamber (thus including singular labels). -/
def flagDegree (c : Chamber) (t : TorusAngles) : Option ℕ :=
  e.i.deg? (flagBoundaryTarget c t) (flagRow c t) (e.flagSol c t)

end Yamabe.TorusCap.ChamberDegree.ExteriorData

end

end

end OAI
