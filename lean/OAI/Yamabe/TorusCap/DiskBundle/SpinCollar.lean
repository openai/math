module
public import OAI.Yamabe.TorusCap.DiskBundle.SpinFrame
public import OAI.Yamabe.TorusCap.DiskBundleSpinAxialSymmetry
public import OAI.Yamabe.Monopole.SpinCore

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole

/-- Lift of unit-turn 01 rotation through `E4.quat`. -/
def spin01 (s : ℝ) : Spin4 :=
  let q := Sp1.diag (Circle.exp (Real.pi * s))
  (q⁻¹, q)

/-- Lift the slope-dependent constant rotation. -/
def spin12 (p : Slope) : Spin4 :=
  Spin4.pick (rot p)

/-- Change of combined frame collar → global. The SO part is the mandated
solder rotation. The gauge half compensates its meridional spin monodromy,
provided `DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z`. -/
def collar (p : Slope) (t : TorusAngles) (y : UnitAddCircle) : SpinGaugeGroup :=
  SpinGaugeGroup.proj0 (spin01 (circleLog y) * spin12 p, axialTransport t (p.multiplicity * (circleLog y)))

/-- Combined frame data on the cigar. -/
abbrev framedSpinBundle (p : Slope) (t : TorusAngles) : FramedBundle DiskBundle Tor3 SpinGaugeGroup :=
  ⟨1, fun z => collar p t (z.2 1)⟩

end Yamabe.TorusCap.DiskBundle

end

end

end OAI
