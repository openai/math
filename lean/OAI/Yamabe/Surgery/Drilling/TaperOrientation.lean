module

public import OAI.Yamabe.Surgery.Drilling.TaperSmooth
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Yamabe.Fredholm

public theorem solder_orientation :
    ∀ (R t : ℝ) (w : ℂ × CoreTorus), Solder.orient (solder R t) w = DiskBundle.orientation := by
  intro R t w
  apply (LinearOrientation.cmap (solder R t w)).symm_apply_eq.mpr
  have h : 0 < (profile R t ‖w.1‖).det (DiskBundle.radius w) := by
    rw [← coordinate_identities.det_coframeMap]
    exact solder_det_pos ..
  exact (radial_identities.pos _ _ h).2.symm

end Yamabe.Surgery.Drilling.Taper

end OAI
