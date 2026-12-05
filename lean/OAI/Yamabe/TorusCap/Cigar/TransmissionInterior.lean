module
public import OAI.Yamabe.TorusCap.Cigar.TransmissionReference
public import OAI.Yamabe.TorusCap.BoundaryGaugeProblem
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

abbrev capInteriorProblem (p : Slope) (t : TorusAngles) : InteriorProblem traceAction :=
  collarProblem (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p)

end Yamabe.TorusCap.Cigar

end

end

end OAI
