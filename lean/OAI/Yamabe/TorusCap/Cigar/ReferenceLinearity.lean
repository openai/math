module

public import OAI.Yamabe.Polarization.TraceLinearity
public import OAI.Yamabe.Polarization.DiskBundle
public import OAI.Yamabe.TorusCap.Cigar.TransmissionInterior
import OAI.Yamabe.Polarization.ReferenceLinearity
import OAI.Yamabe.TorusCap.Cigar.TransmissionField
import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

/-!
The cap interior has a complex-linear infinitesimal action and equation at the reference
field.
-/

namespace OAI

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 512
open scoped Yamabe.NormedInstances

namespace Yamabe.TorusCap.Cigar
open Manifolds Monopole Polarization Boundary.Collar

/-- Both arrows of the interior linearization at the cap's reference field are
exactly complex linear. -/
public theorem complexLinearAt_capField {p : Slope} {t : TorusAngles}
    (h : CollarCompatible (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p)) :
    ((standardOnSeam_diskBundle p t).collarComplexData h).ComplexLinearAt (capField t) := by
  have hh := (standardOnSeam_diskBundle p t).toIsPolarization.complex_linear_at_reference changeFrame_spinDiag h.validEquation
    (by rw [Bundle.rotationBundle_one]; exact DiskBundle.equation_alpha p)
    (DiskBundle.fderiv_rx_equation p) (cfg_capField t)
  exact ⟨hh.1, hh.2⟩

end Yamabe.TorusCap.Cigar

end OAI
