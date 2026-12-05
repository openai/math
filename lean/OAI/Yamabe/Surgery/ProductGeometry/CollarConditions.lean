module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfacePantsData
public import OAI.Yamabe.Surgery.CoframePair
public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OAI

/-!
# Geometry along the thick part of an open seam

Part of the `M` geometry of the block manifold in `B`. In a standard
face chart (normal cuff coordinates × transverse pants), we seek an
almost-Kähler recipe for small positive pin widths. We need two such
recipes per seam, agreeing as germs across the seam. They should
match the block-interior and toric geometry, and have bounded weights
and tiny weighted torsion.

Here is the interface common to either side of a seam.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.CollarSystem

open Manifolds Filter Topology

abbrev Face := Collar Pants
abbrev Pair := Cyl × Cyl
abbrev Sewn := Face → SignedCalibration (TangentFiber Face)
abbrev Panels := ℝ → Sewn

/-- Exact model overlapping block interior. -/
def cusped (x : Face) : SignedCalibration (TangentFiber Face) :=
  SurfaceCalibration.prod (cusp x.1.1) (pantsStatic x.2)

/-- Product model with pin of width `s`, before shear and rotation. -/
def static (s : ℝ) (x : Face) : SignedCalibration (TangentFiber Face) :=
  SurfaceCalibration.prod (pinchedCollar s x.1.1) (pantsStatic x.2)

/-- Smooth validity and the estimates. Constants: weight bound `B`,
general local bound `C`, small weighted-torsion tolerance `η`.

Here `w` will be a recipe at some fixed width. In particular
we need regularity as a *constant* family in the eventual threshold
parameter, not jointly over widths. -/
structure CalibrationBoundsAt (w : Sewn) (x : Face) (B C η : ℝ) : Prop where
  reg : ∀ t : ℝ, SignedCalibration.RegularAt (fun _ => w) t x
  area : (w x).area = productArea Cyl.area (Pants.area x.2)
  qlo : B⁻¹ ≤ (w x).weight
  qhi : (w x).weight ≤ B
  slope : UnitBallBound (w x).metric C (w x).logDerivative
  tiny : ∀ n ∈ (w x).phaseClass, UnitBallBound (w x).metric η n.2
  normal : ∀ v : TangentFiber Cyl, x.1.1 ^ 2 * (w x).metric (v,0) (v,0) ≤ C * ‖v‖ ^ 2
  transverse : ∀ v : TangentFiber Pants, (w x).metric (0,v) (0,v) ≤ C * Pants.metric x.2 v v

/-- Valid locally at each interior transverse point as pin width
`s → 0+`, with signed normal momentum near zero.
Exact outside depth 0.6 (for overlap, including arc band). -/
structure CollarConditions (w : Panels) (B : ℝ) : Prop where
  good {z : Face} : z.1.1 = 0 → z.2 ∈ interior Pants.core → ∀ {η : ℝ}, 0 < η →
    ∃ C, 1 ≤ C ∧ ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z, CalibrationBoundsAt (w sx.1) sx.2 B C η
  band {z : Face} : z.2 ∈ interior Pants.core →
    ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z, sx.1 ^ (0.6 : ℝ) ≤ sx.2.1.1 →
      w sx.1 =ᶠ[𝓝 sx.2] cusped

end Yamabe.Surgery.ProductGeometry.CollarSystem

end

end

end OAI
