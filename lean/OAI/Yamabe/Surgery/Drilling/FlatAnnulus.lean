module

public import OAI.Yamabe.Surgery.Drilling.AnnulusGeometry
public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.Surgery.Drilling.TaperData
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation
import OAI.Yamabe.Surgery.Drilling.AnnulusCoordinates

namespace OAI

/-! # Matching through the corner cover -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Surgery.Drilling.CornerProfile.LocalModel

open Yamabe.Surgery.Drilling.HolonomyTransfer

open Manifolds TorusCap _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

venues X E

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Identification for the metric and orientation in the would-be drill
disk, before any drilling modification of the geometry. -/
theorem capped_flat
    {P : CornerProfile} {δ R : ℝ} {raw : AmbientCapPoint → X} {o : Orientation X} {b : HybridGeometry X}
    (h : P.LocalModel δ R raw o b) (ht : DoubleCornerChart δ raw)
    (hR : 1 ≤ R) (hs : Real.exp (-R) / 40 * 10 ≤ δ)
    (w : AmbientCapPoint) (hw : ‖w.1‖ < 10) :
    b.g.pull (capped (Real.exp (-R) / 40) raw) w = Solder.metric (Taper.flat R) w ∧
    o.pull (capped (Real.exp (-R) / 40) raw) w = DiskBundle.orientation := by
  obtain ⟨v, hv⟩ := exists_lift (y := w) LocalDiffeomorphismAt.id
  have hp := hv.presents h ht ((mul_lt_mul_of_pos_left hw (k_pos R)).trans_le hs)
  rw [← flat_orient (w := w) hR]
  exact rotate_match hp (hv.flat hw P R)

end Yamabe.Surgery.Drilling.CornerProfile.LocalModel

end
end OAI
