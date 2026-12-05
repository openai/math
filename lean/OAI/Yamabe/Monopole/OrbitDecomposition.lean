module
public import OAI.Yamabe.Monopole.OrbitSets
public import OAI.Yamabe.Monopole.OrbitRepresentatives
import OAI.Yamabe.Monopole.OrbitStabilizers
import OAI.Yamabe.Monopole.OrbitClassification
import OAI.Yamabe.Monopole.OrbitConjugation

namespace OAI

public section
namespace Yamabe.Monopole.CalibratedOrbit

theorem classify (x : Spinor)
    (hm : GaugeAlgebra.node (some 1) (Spinor.moment x 0) = Spinor.moment x 0)
    (hr : Spinor.moment x 1 = 0)
    (hi : Spinor.moment x 2 = 0)
    (hx : ‖x‖ = 1) (he : ‖Spinor.moment x 0‖ = 1) :
    x ∈ all :=
  Orbit.classify x hm hr hi hx he

theorem orbit_disjoint {i j : CalibratedOrbit} (h : i ≠ j) : Disjoint i.orbit j.orbit :=
  Orbit.orbit_disjoint h

theorem phase_v0 (i : CalibratedOrbit) (z : Circle) :
    Spinor.gaugeLift0 (i.phaseLift z) i.v = (z:ℂ) • i.v :=
  Orbit.phase_v0 i z

theorem j_v0 (i : CalibratedOrbit) :
    Spinor.gaugeLift0 i.jLift i.v = Spinor.j i.rev.v :=
  Orbit.j_v0 i

theorem reg_orbit_act_zero {x : Spinor} (hx : x ∈ regularOrbit.orbit)
    (T : GaugeAlgebra) (h : Spinor.act T x = 0) : T = 0 :=
  Orbit.reg_orbit_act_zero hx T h

end Yamabe.Monopole.CalibratedOrbit

end
end OAI
