module

public import OAI.Yamabe.CountTransfer.SectorLaw

namespace OAI

public section

set_option autoImplicit false

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

/-- Index/orientation and gauge connectivity inputs to the final count.
For example, available if the final manifold were diffeomorphic to the sphere. -/
structure SectorConditions (s : CountTransfer) : Prop where
  integral : ∀ B v, s.Mark .new B v → ∀ S, Fredholm.HasIntegralCount (s.equation .new) B S
  null : ∀ B v, s.Mark .new B v → ∀ h, B.Gauge B 0 h →
    HomotopicToOne (MarkedFillings.capGauge (s.glue .new).right v v h)

end Yamabe.CountTransfer

end

end OAI
