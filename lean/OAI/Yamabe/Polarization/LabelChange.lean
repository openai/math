module

public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollarIdentities
import OAI.Yamabe.TorusCap.SpinGeometry.SpinAxialIdentities

/-!
Changing the axial label multiplies the tube frame by a diagonal loop that preserves the
reference polarization.
-/

namespace OAI

noncomputable section

namespace Yamabe.Polarization

open Manifolds Monopole TorusCap

variable {p : Slope} {t t' : TorusAngles}

/-- Difference of cap belts, pulled back to the three-torus. -/
public def labelChange (p : Slope) (t t' : TorusAngles) (y : Tor3) : SpinGaugeGroup :=
  DiskBundle.collar p t' (y 1) * (DiskBundle.collar p t (y 1))⁻¹

section

variable (p t t')

private theorem axialTransport_sub (r : ℝ) : axialTransport (t' - t) r = axialTransport t' r *
    (axialTransport t r)⁻¹ := by
  rw [axialTransport, smul_sub, TorusAngles.diag_sub, div_eq_mul_inv, map_mul, map_inv, map_mul, map_inv]
  rfl

private theorem labelChange_eq (y : Tor3) :
    labelChange p t t' y = SpinGaugeGroup.gauge (axialTransport (t' - t) (p.multiplicity * circleLog (y 1))) := by
  rw [labelChange, DiskBundle.collar, DiskBundle.collar, ← map_inv, ← map_mul, axialTransport_sub]
  rw [← SpinGaugeGroup.proj_inr]
  apply congrArg SpinGaugeGroup.proj0
  exact Prod.ext (mul_inv_cancel _) rfl

public theorem labelChange_diag (y : Tor3) :
    ∃ d, labelChange p t t' y = SpinGaugeGroup.proj (1, DiagonalTorus.gauge d) := by
  rw [labelChange_eq]
  rw [← SpinGaugeGroup.proj_inr]
  exact ⟨_, rfl⟩

public theorem labelChange_mul_frame (z : ℝ × Tor3) :
    labelChange p t t' z.2 * (DiskBundle.framedSpinBundle p t).frame z = (DiskBundle.framedSpinBundle p t').frame z :=
  inv_mul_cancel_right _ _

/-- Diagonal loops commute pointwise with any spin-diagonal element. -/
public theorem commute_labelChange (y : Tor3) {k : SpinGaugeGroup}
    (h : ∃ s d, k = SpinGaugeGroup.proj (s, DiagonalTorus.gauge d)) :
    Commute k (labelChange p t t' y) := by
  obtain ⟨s, d, rfl⟩ := h
  obtain ⟨d', hd'⟩ := labelChange_diag p t t' y
  rw [hd']
  apply Commute.map
  exact Prod.ext (Commute.one_right s) ((Commute.all d d').map DiagonalTorus.gauge)

public theorem rot_labelChange (y : Tor3) :
    SpinGaugeGroup.rot (labelChange p t t' y) = 1 := by
  rw [labelChange_eq, SpinGaugeGroup.rot_gauge]

public theorem labelChange_zero : labelChange p t t' 0 = 1 := by
  rw [labelChange_eq, Pi.zero_apply, circleLog_zero, mul_zero, axialTransport_zero, map_one]

end

variable (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
variable (ht' : DiagonalTorus.gauge t'.diag ^ p.multiplicity = GaugeGroup.z)
include ht ht'

public theorem smooth_labelChange : Smooth ⊤ (labelChange p t t') :=
  ((DiskBundle.smooth_collar ht').gmul (DiskBundle.smooth_collar ht).ginv).comp (smooth_apply 1)

/-- For labels satisfying monodromy, the loop respects addition. -/
public theorem labelChange_add (y z : Tor3) :
    labelChange p t t' (y + z) = labelChange p t t' y * labelChange p t t' z := by
  rw [labelChange_eq, labelChange_eq, labelChange_eq, ← map_mul, ← axialTransport_add, ← mul_add]
  have h : Function.Periodic (fun r : ℝ => axialTransport (t' - t) (p.multiplicity * r)) 1 := by
    intro r
    dsimp only
    rw [mul_add, mul_one, axialTransport_add, axialTransport_sub t t' p.multiplicity,
      axialTransport_natCast, axialTransport_natCast, ht, ht', mul_inv_cancel, mul_one]
  apply congrArg SpinGaugeGroup.gauge
  have e : (circleLog ((y + z) 1) : UnitAddCircle) = ↑(circleLog (y 1) + circleLog (z 1)) := by
    rw [coe_circleLog, AddCircle.coe_add, coe_circleLog, coe_circleLog, Pi.add_apply]
  exact congrArg h.lift e

end Yamabe.Polarization

end

end OAI
