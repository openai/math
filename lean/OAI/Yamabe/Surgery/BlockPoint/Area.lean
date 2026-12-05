module
public import OAI.Yamabe.Surgery.BlockPoint.AreaData
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Surgery.BlockVolume.AreaVolume
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Surgery.AreaPairing.AreaPair

namespace OAI

/-!
# Ambient block area

The raw area is the direct sum of the two area tensors; the component
calculation also gives a pullback description implying smoothness. Its square
witnesses a nonvanishing volume. Record the collar expressions used near the
seams and corners.
-/

namespace Yamabe.Surgery.BlockPoint

open Manifolds ProductGeometry AreaPairing
open Klein (width)

public theorem area_pull_firstMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    (area (firstMap e x)).pull (diff (firstMap e) x) =
      productArea Cyl.area (Pants.area x.2) := by
  apply ext_pair
  intro u v
  rw [pull_pair, diff_firstMap e hx, diff_firstMap e hx, area_eq]
  simp only [firstMap, prod_pair, cyl_pair, Pants.area_cuff _ hx]

public theorem area_pull_secondMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    (area (secondMap e x)).pull (diff (secondMap e) x) =
      productArea Cyl.area (Pants.area x.2) := by
  apply ext_pair
  intro u v
  rw [pull_pair, diff_secondMap e hx, diff_secondMap e hx, area_eq]
  simp only [secondMap, prod_pair, cyl_pair, Pants.area_cuff _ hx]
  exact add_comm ..

public theorem area_pull_sectorMap (s : Sector) {x : CornerCoord} (hp : |x.1.1| < width)
    (hq : |x.2.1| < width) :
    (area (sectorMap s x)).pull (diff (sectorMap s) x) =
      productArea Cyl.area Cyl.area := by
  apply ext_pair
  intro u v
  rw [pull_pair, diff_sectorMap s ⟨hp, hq⟩, diff_sectorMap s ⟨hp, hq⟩, area_eq]
  simp only [sectorMap, prod_pair, cyl_pair, Pants.area_cuff _ hp, Pants.area_cuff _ hq]

private theorem pants_ne (y : Pants) : Pants.area y ≠ 0 := by
  obtain ⟨f, x, rfl, h⟩ := Pants.exists_fermiChart y
  have h' := h.self_of_nhds.area_eq (1, 0) (0, 1)
  intro he
  rw [he] at h'
  change (0:ℝ) = _ at h'
  norm_num at h'

public theorem areaVolume_ne_zero (z : BlockPoint) :
    areaVolume (area z) ≠ 0 := by
  rw [area_eq]
  exact areaVolume_productArea_ne_zero (pants_ne _) (pants_ne _)

public theorem vsm_area :
    ((1 : VectorBundle BlockPoint ℝ).forms 2).SmoothSection ⊤ area := by
  have eq : area = fun z =>
      pullForm (fun x : BlockPoint => x.coordinates.1) Pants.area z +
      pullForm (fun x : BlockPoint => x.coordinates.2) Pants.area z := by
    funext z
    have h : SmoothAt 1 coordinates z := (smooth_coordinates z).of_le le_top
    change _ = Alternating.pull (diff (fun x : BlockPoint => x.coordinates.1) z) (Pants.area z.coordinates.1) +
      Alternating.pull (diff (fun x : BlockPoint => x.coordinates.2) z) (Pants.area z.coordinates.2)
    rw [diff_fst h, diff_snd h, diff_coordinates]
    rfl
  rw [eq]
  refine Bundle.SmoothSection.add ?_ ?_
  · exact Pants.area_smooth.pullForm smooth_coordinates.fst
  · exact Pants.area_smooth.pullForm smooth_coordinates.snd

end Yamabe.Surgery.BlockPoint

end OAI
