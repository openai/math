module
public import OAI.Yamabe.Monopole.GaugeCoverSmooth
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Winding

namespace OAI

namespace Yamabe.Monopole.UniversalGaugeCover

open Manifolds

public theorem wind_realize {a b} (ha : toGaugeGroup a = 1) (hb : toGaugeGroup b = 1) :
    ∃ f : UnitAddCircle × UnitAddCircle → GaugeGroup, Smooth ⊤ f ∧
      wind (fun t => f ((t : ℝ), 0)) = a ∧
      wind (fun t => f (0, (t : ℝ))) = b :=
  cover.wind_pair ha hb

end Yamabe.Monopole.UniversalGaugeCover

end OAI
