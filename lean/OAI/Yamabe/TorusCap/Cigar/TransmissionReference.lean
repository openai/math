module
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.TorusCap.Cigar.TransmissionRank
public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Gauge.SobolevOrder
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

/-- Reference cigar solution in Sobolev variables. -/
def capField (t : TorusAngles) : ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup)
    (gaugeOrder + 1) :=
  toConfigurationSpace 1 (gaugeOrder + 1) (DiskBundle.referenceConfiguration t)

end Yamabe.TorusCap.Cigar

end

end

end OAI
