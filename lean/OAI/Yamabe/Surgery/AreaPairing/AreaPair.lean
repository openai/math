module
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge

namespace OAI

public section
namespace Yamabe.Surgery.AreaPairing

open Manifolds ProductGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ext_pair {a b : Alternating E ℝ 2}
    (h : ∀ x y : E, a ![x, y] = b ![x, y]) : a = b := by
  ext v
  rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl, h]

theorem pull_pair (a : Alternating E ℝ 2) (L : F →L[ℝ] E) (x y : F) :
    a.pull L ![x, y] = a ![L x, L y] := by
  change a (fun i => L (![x, y] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem prod_pair (a : Alternating E ℝ 2) (b : Alternating F ℝ 2) (x y : E × F) :
    productArea a b ![x, y] = a ![x.1, y.1] + b ![x.2, y.2] := by
  rw [productArea, ContinuousAlternatingMap.add_apply, pull_pair, pull_pair]; rfl

theorem cyl_pair (u v : ℝ × ℝ) :
    Cyl.area ![u, v] = u.1 * v.2 - u.2 * v.1 := by
  rw [Cyl.area, Alternating.scalarWedge_one_one, mul_comm u.2]
  rfl

end Yamabe.Surgery.AreaPairing

end

end OAI
