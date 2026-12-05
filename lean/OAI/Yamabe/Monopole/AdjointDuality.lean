module
public import OAI.Yamabe.Monopole.GaugeGroupAd
public import OAI.Yamabe.Monopole.DualityRepresentations
public import OAI.Yamabe.Monopole.GaugeSDNode

namespace OAI

/-!
# self-dual components action through rotations and the adjoint

Used also before a combined bundle is chosen.
-/

public section
noncomputable section
namespace Yamabe.Monopole.DualityComponents
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

variable (r : SO4) (g : AdjointGaugeGroup) (i : Node) (x : DualityComponents GaugeAlgebra)

private theorem node_mapL_adj :
    node i (mapL (AdjointGaugeGroup.ad g).toContinuousLinearMap x) =
      mapL (AdjointGaugeGroup.ad g).toContinuousLinearMap (node i x) := by
  refine ext (fun j => ?_)
  simp only [node_apply, mapL_apply, ContinuousLinearEquiv.coe_apply, AdjointGaugeGroup.node_ad]

theorem norm_rotMap_ad : ‖rotMap (r, AdjointGaugeGroup.ad g) x‖ = ‖x‖ := by
  exact norm_rotMap (r, AdjointGaugeGroup.ad g) (AdjointGaugeGroup.norm_ad g) x

theorem node_rotMap_ad :
    node i (rotMap (r, AdjointGaugeGroup.ad g) x) = rotMap (r, AdjointGaugeGroup.ad g) (node i x) := by
  rw [rotMap_apply, rotMap_apply, node_mapL_adj, node, mapL_rot]

theorem norm_node_rotMap_ad :
    ‖node i (rotMap (r, AdjointGaugeGroup.ad g) x)‖ = ‖node i x‖ := by
  rw [node_rotMap_ad, norm_rotMap_ad]

theorem norm_rotMapAnti_ad : ‖rotMapAnti (r, AdjointGaugeGroup.ad g) x‖ = ‖x‖ := by
  exact norm_rotMapAnti (r, AdjointGaugeGroup.ad g) (AdjointGaugeGroup.norm_ad g) x

theorem node_rotMapAnti_ad :
    node i (rotMapAnti (r, AdjointGaugeGroup.ad g) x) = rotMapAnti (r, AdjointGaugeGroup.ad g) (node i x) := by
  rw [rotMapAnti_apply, rotMapAnti_apply, node_mapL_adj, node, mapL_rotAnti]

theorem norm_node_rotMapAnti_ad :
    ‖node i (rotMapAnti (r, AdjointGaugeGroup.ad g) x)‖ = ‖node i x‖ := by
  rw [node_rotMapAnti_ad, norm_rotMapAnti_ad]

end Yamabe.Monopole.DualityComponents

end

end

end OAI
