module

public import OAI.Yamabe.Surgery.CornerFrames
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Surgery.BlockGeometry.Compatibility
public import OAI.Yamabe.Surgery.HardyCut

namespace OAI

/-!
Geometry after surgery on the arc torus. The uniform bounds are used to construct the reference
geometry for localization.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Set Topology

namespace Yamabe.Surgery.ArcTorus

open Manifolds
open scoped Yamabe.NormedInstances

venue X (Rn 4)

/-- We use the same parameters as `BlockGeometry.UniformBounds`.
Additionally `r` is the certified exceptional corner size (there called radius).
-/
structure InitialReference (B C η S R r : ℝ) (cap : ExceptionalChart X) where
  /-- Family, parametrized by threshold D. -/
  geometry : ℝ → X → CalibrationClass (TangentFiber X)
  regularity (D : ℝ) (x : X) : CalibrationClass.RegularAt geometry D x
  volume (D : ℝ) (x : X) : (geometry D x).volume ≠ 0
  bound (D : ℝ) (x : X) : (geometry D x).Bound B C
  /-- Cut-wall bijection, independent of threshold D.
  This is NOT the punctured marking `op.mark`. -/
  ι : blockManifold ≃ X
  wall : Set X
  d : ℝ
  depth : ToricCorner.thin R (0.55 * S) < d
  hardy (D) :
    HardyCutoff ι wall d (fun x => (geometry D x).metric) (fun x => (geometry D x).axis) C
  ramp (D : ℝ) (x : X) : η < (geometry D x).torsion.norm →
    ∃ z, (ι ∘ blockMap) z = x ∧
      SectorBounds C S R D (Riemannian.pull (ι ∘ blockMap) (fun y => (geometry D y).metric)) z
  small : r ≤ cap.width
  exc_mark {z : CornerCoord} (hz : z ∈ CornerCoord.box r) :
    ι (exceptionalChart z) = cap z
  exceptional (D) {s : Sector} (hs : s.fan = 4) {z : CornerCoord}
      (hp : z.1.1 ∈ Ico 0 r) (hq : z.2.1 ∈ Ico 0 r) :
    let plot := (ι ∘ blockMap) ∘ BlockPoint.sectorMap s
    plot z ∉ wall ∧
    CalibrationClass.pullFamily plot geometry D z =
      (SurfaceCalibration.prod (ProductGeometry.pinchedCollar (ToricCorner.thin R 1) z.1.1) (ProductGeometry.pinchedCollar (ToricCorner.thin R 1) z.2.1)).forgetSign

end Yamabe.Surgery.ArcTorus

end

end

end OAI
