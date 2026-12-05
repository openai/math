module

public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.PairedFillings.TorusBoundary

namespace OAI

/-!
Matching the surgery-stage gluing data with adapted corner coordinates.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling

open Manifolds TorusCap

structure ChartCompatibility (s : PairedFillings) (c : AmbientCapPoint → s.filling .old) : Prop where
  cornerChart : CornerChart 10 c
  right : (s.glue .old).right = c ∘ DiskBundle.val
  tube : (s.glue .old).tube.embedding =
    fun v => c (DiskBundle.markedPolar .old (1 - v.1, v.2))

end Yamabe.Surgery.Drilling

end

end OAI
