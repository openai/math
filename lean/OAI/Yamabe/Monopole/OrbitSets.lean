module

public import OAI.Yamabe.Monopole.OrbitLifts
public import OAI.Yamabe.Monopole.SpinorTensor
public import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace OAI

/-! Equality orbits and distance to them. -/

@[expose] public noncomputable section
namespace Yamabe.Monopole

def CalibratedOrbit.orbit (i : CalibratedOrbit) : Set Spinor :=
  Set.range fun g : CoveringGaugeGroup => Spinor.gaugeLift0 g i.v

def CalibratedOrbit.all : Set Spinor := ⋃ i : CalibratedOrbit, i.orbit

abbrev Spinor.distRegularOrbit (v : Spinor) : ℝ := Metric.infDist v CalibratedOrbit.regularOrbit.orbit

abbrev Spinor.distCalibratedOrbits (v : Spinor) : ℝ := Metric.infDist v CalibratedOrbit.all

end Yamabe.Monopole
end

end OAI
