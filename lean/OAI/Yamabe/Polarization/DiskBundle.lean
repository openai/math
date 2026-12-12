module

public import OAI.Yamabe.Polarization.GluingData
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Polarization.FrameChange

/-!
The standard cap polarization agrees with the reference complex structure in the boundary
frame.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Polarization

open Manifolds Monopole TorusCap Index.GaugeSign

theorem isPolarization_reference (X : Type) [TopologicalSpace X] [Space X] :
    IsPolarization (X := X) 1 (fun _ => reference) :=
  IsPolarization.of_frame (fun _ => isFiberPolarization_reference) (fun _ => by
    change SmoothAt _ (fun _ => changeFrame (1 : SpinGaugeGroup)⁻¹ reference) _
    exact smoothAt_const)

/-- The standard polarization works on the reference cap: `reference` is invariant
under the cap belt, so the seam condition holds. -/
theorem standardOnSeam_diskBundle (p : Slope) (t : TorusAngles) :
    StandardOnSeam (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (fun _ => reference) := by
  refine ⟨isPolarization_reference DiskBundle, fun y => ?_⟩
  exact (changeFrame_spinDiag _ _).symm

end Yamabe.Polarization

end

end

end OAI
