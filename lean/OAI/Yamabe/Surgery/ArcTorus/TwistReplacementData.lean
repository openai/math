module

public import OAI.Yamabe.Surgery.TorusSurgery.OperationData
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Surgery.ArcTorus.MeridianTwist

namespace OAI

public section

namespace Yamabe.Surgery.ArcTorus

/-- TorusSurgery replacing a tube around the ear torus. -/
@[expose] noncomputable def replacement {X : Type} (w : ℝ) (e : Coord → X) :
    TorusSurgery X Coord where
  zone := tubeDomain w
  axis := ArcTorus.axis
  tube := e
  twist := MeridianTwist.twist w

end Yamabe.Surgery.ArcTorus

end

end OAI
