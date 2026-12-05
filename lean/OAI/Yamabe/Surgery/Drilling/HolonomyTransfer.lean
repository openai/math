module

public import OAI.Yamabe.Surgery.Drilling.FlatAnnulus
public import OAI.Yamabe.Surgery.Drilling.GlueChartMaps
public import OAI.Yamabe.Surgery.Drilling.Reference
public import OAI.Yamabe.Localization.CoreGeometry
import OAI.Yamabe.Surgery.Drilling.InnerAnnulus

namespace OAI

/-! # Holonomy-transfer corridor in the drilled geometry

The proof proceeds in the following steps.

* Scales: Scale inequalities using the profile assumptions.
* Response: Two block formulas, determinant, distortion, arithmetic.
* Lift: Local half lifts over a chart.
* Coordinate: Rotation to the cap convention. Flattened cap formula.
* Flat: Matching the metric and orientation through the double cover.
* TaperedCorner: Context of drill augmentation; annulus map and coframe definitions.
* Geom: Inner coframe (from taper geometry).
* Outer: Outer coframe (via rotation on the half lift); matching.
* Valid: Estimates and holonomy corridor validity.
* Terminal: What happens at the inner end.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Surgery.Drilling

open Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter
open Manifolds TorusCap _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

/-- The radial corridors required on the old filling:
* to the surgery seam at full drill;
* at any stage, to a tiny torus about the core (for pocket analysis).
-/
theorem annulus (P : CornerProfile) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ s : PairedFillings,
      ∀ raw : AmbientCapPoint → s.filling .old, DoubleCornerChart δ raw → ChartCompatibility s (capped (Real.exp (-R) / 40) raw) →
      ∀ b b₂ : HybridGeometry (s.filling .old), P.LocalModel δ R raw (s.orientation .old) b →
      ∀ act tap, Augmented (capped (Real.exp (-R) / 40) raw) act tap
        (Taper.solder R tap) b b₂ →
      (1 ≤ tap → Holonomy.ExteriorHolonomy (s.orientation .old) b₂ R (s.glue .old).tube) ∧
      (∀ toy : Holonomy.CoreModel, toy.Regular → ∀ hot h,
        Holonomy.RescaledCore toy R hot (s.orientation .old) b₂ (s.glue .old).right h →
        Real.exp (-2 * R) ≤ toy.radiusFactor * h / 2 →
        Holonomy.CoreHolonomy toy R hot (s.orientation .old) b₂ (s.glue .old).right
          (Solder.pull DiskBundle.val (Taper.solder R tap))) := by
  obtain ⟨C, hC⟩ := profileBound P
  obtain ⟨Cm, _, hm⟩ := Taper.mer_bounds
  obtain ⟨CM, _, hM⟩ := Taper.frame_bounds
  filter_upwards [eventually_large hδ C Cm CM] with R hR
  intro s raw ht hi b b₂ hb act tap ha
  let t : TaperedCorner (s.filling .old) := {
    P := P
    δ := δ
    R := R
    raw := raw
    o := s.orientation .old
    b₀ := b
    b := b₂
    act := act
    cornerChart := tap
    doubleChart := ht
    reference := hb
    aug := ha
    C := C
    Cm := Cm
    CM := CM
    profile := hC
    mer := fun _ h => (hm _ _ _ h).1
    frame := hM R tap
    large := hR
  }
  exact ⟨t.seam _ hi.tube, t.physical_core _ hi.right⟩

end Yamabe.Surgery.Drilling

end
end OAI
