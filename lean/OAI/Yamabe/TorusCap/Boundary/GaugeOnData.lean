module

public import OAI.Yamabe.TorusCap.BoundaryFieldAction
public import OAI.Yamabe.TorusCap.Hexagonal.Basic
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.ThreeTorus
public import OAI.Yamabe.Manifolds.Lie.Charts

namespace OAI

/-! Raw boundary gauge action. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Manifolds Monopole

/-- The affine gauge formula on tangential data. -/
@[expose]
def onGauge (g : Tor3 → GaugeGroup) (u : Tor3 → TangentialFiber) (y : Tor3) : TangentialFiber :=
  TangentialFiber.mk
    (fun i => Lie.Ad GaugeGroup (g y) ((u y).connection i) +
      Lie.logDerivative (fun z => (g z)⁻¹) y (Hexagonal.e i))
    (Spinor.gauge (g y) ((u y).spinor))

lemma onGauge_a (g : Tor3 → GaugeGroup) (u : Tor3 → TangentialFiber) (y : Tor3) (i : Fin 3) :
    (onGauge g u y).connection i =
    Lie.Ad GaugeGroup (g y) ((u y).connection i) + Lie.logDerivative (fun z => (g z)⁻¹) y (Hexagonal.e i) := by
  rw [onGauge,TangentialFiber.a_mk]
lemma onGauge_v (g : Tor3 → GaugeGroup) (u : Tor3 → TangentialFiber) (y : Tor3) :
    (onGauge g u y).spinor = Spinor.gauge (g y) ((u y).spinor) := by
  rw [onGauge,TangentialFiber.v_mk]

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
