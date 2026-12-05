module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceConvertedData
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.GeometryData
public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
# Pants surfaces
-/

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry

open Manifolds

/-- The unmodified geodesic recipe. -/
def pantsHyper (x : Pants) : SurfaceCalibration (ℝ×ℝ) :=
  SurfaceCalibration.flat (Pants.metric x) (Pants.area x) 1 0

open Classical in
/-- The static (unpinned) core interior recipe, with all cuff ends
converted from hyperbolic to exact cusps through weighted profiles. -/
def pantsStatic (x : Pants) : SurfaceCalibration (ℝ×ℝ) :=
  if h : ∃ i, x ∈ Pants.band i then
    SurfaceCalibration.pull (diff (Pants.inverseCollar h.choose) x) (converted 0 x.boundary)
  else pantsHyper x

end Yamabe.Surgery.ProductGeometry

end

end

end OAI
