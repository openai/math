module
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Surgery.BlockPoint.SeamStepData
public import OAI.Yamabe.Surgery.BlockPoint.AreaData
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCornerProfileData
public import OAI.Yamabe.Surgery.CoframePair
public import OAI.Yamabe.Surgery.ToricCorner.PitchScale
public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Surgery.HardyBlockMetric
public import OAI.Yamabe.Surgery.SectorEstimates.Block

namespace OAI

/-!
# Geometry positioned on the raw blocks

This package is used between the toric/seam construction and work on the arc.
Agreement across each seam means agreement (including the threshold family)
as germs on the ambient extensions. Thus, after descent, the unsigned
almost-Kähler data are smooth also around all corner tori. Here we retain a
signed area choice on each block.
-/

@[expose] public section
open Filter Set Topology
open Yamabe Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section
namespace Yamabe.Surgery.BlockGeometry
open ProductGeometry BlockPoint

/-- A path of block fields; first argument is the threshold parameter D. -/
abbrev BlockFamily := ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint)

/-- Family smoothness and bounds at a point. -/
structure BoundsAt (B C : ℝ) (w : BlockFamily) (D : ℝ) (x : BlockPoint) : Prop where
  reg : SignedCalibration.RegularAt w D x
  area : (w D x).area = BlockPoint.area x
  bound : (w D x).Bound B C
  hardy : HardyPoint C x (w D x).metric

/-- Complete pre-twist block package (band/product assumptions separately).
All constants independent of D and R; R is here supplied as a probe depth. -/
structure UniformBounds (B C η S R radius : ℝ) (w : BlockFamily) : Prop where
  point (D : ℝ) {x : BlockPoint} : x ∈ core → BoundsAt B C w D x
  sectorBounds (D : ℝ) {x : BlockPoint} : x ∈ core →
    (w D x).torsion.norm ≤ η ∨ SectorBounds C S R D (fun y => (w D y).metric) x
  step {e : Seam} {x : BlockPoint} : x ∈ firstFace e → ∀ᶠ y in 𝓝 x, ∀ D,
    SignedCalibration.pullFamily (BlockPoint.step e) w D y = (w D y).signed e.sign
  exceptional (D : ℝ) {s : Sector} {z : CornerCoord} : s.fan = 4 →
    z.1.1 ∈ Ico 0 radius → z.2.1 ∈ Ico 0 radius →
    SignedCalibration.pullFamily (sectorMap s) w D z =
      SurfaceCalibration.prod (pinchedCollar (ToricCorner.thin R 1) z.1.1) (pinchedCollar (ToricCorner.thin R 1) z.2.1)

end Yamabe.Surgery.BlockGeometry

end

end

end OAI
