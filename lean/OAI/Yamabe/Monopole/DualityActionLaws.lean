module
public import OAI.Yamabe.Monopole.SpinGaugeDuality
public import OAI.Yamabe.Monopole.SpinGaugeAdjoint
public import OAI.Yamabe.Monopole.AdjointDuality

namespace OAI

/-!
# Properties of the combined self-dual components action
-/

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped InnerProductSpace Yamabe.NormedInstances

theorem selfDual_proj (x : Spin4 × GaugeGroup) :
    selfDual (proj x) = DualityComponents.rotMap (Spin4.rot x.1, GaugeGroup.ad x.2) := by
  rw [selfDual_apply, rot_proj, adGauge_proj]

theorem selfDual_eq (k : SpinGaugeGroup) :
    selfDual k = DualityComponents.mapG (adGauge k) * DualityComponents.rot (rot k) := rfl

theorem selfDual_spin (s : Spin4) :
    selfDual (spin s) = DualityComponents.rot (Spin4.rot s) := by
  rw [selfDual_eq, adGauge_spin, rot_spin, map_one, one_mul]

theorem selfDual_of_rot_eq_one {k : SpinGaugeGroup} (h : rot k = 1) :
    selfDual k = DualityComponents.mapG (adGauge k) := by
  rw [selfDual_eq, h, map_one, mul_one]

theorem selfDual_gauge (g : GaugeGroup) :
    selfDual (gauge g) = DualityComponents.mapG (GaugeGroup.ad g) := by
  rw [selfDual_of_rot_eq_one (rot_gauge g), adGauge_gauge]

theorem selfDual_gauge_apply (g : GaugeGroup) (v : DualityComponents GaugeAlgebra) (i : Fin 3) :
    selfDual (gauge g) v i = GaugeGroup.ad g (v i) := by
  rw [selfDual_gauge, DualityComponents.mapG_coord]

theorem selfDual_circle (z : Circle) :
    selfDual (gauge (GaugeGroup.circle z)) = 1 := by
  rw [selfDual_gauge, GaugeGroup.ad_circle, map_one]

theorem selfDual_triFlip : selfDual (gauge GaugeGroup.triFlip) = 1 := by
  rw [selfDual_gauge, GaugeGroup.ad_triFlip, map_one]

theorem norm_selfDual (k : SpinGaugeGroup) (v : DualityComponents GaugeAlgebra) :
    ‖selfDual k v‖ = ‖v‖ :=
  DualityComponents.norm_rotMap_ad (rot k) (adj k) v

theorem inner_selfDual (k : SpinGaugeGroup) (v w : DualityComponents GaugeAlgebra) :
    ⟪selfDual k v, selfDual k w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (selfDual k)).mp (norm_selfDual k) v w

theorem node_selfDual (k : SpinGaugeGroup) (i : Node) (v : DualityComponents GaugeAlgebra) :
    DualityComponents.node i (selfDual k v) = selfDual k (DualityComponents.node i v) :=
  DualityComponents.node_rotMap_ad (rot k) (adj k) i v

theorem norm_node_selfDual (k : SpinGaugeGroup) (i : Node) (v : DualityComponents GaugeAlgebra) :
    ‖DualityComponents.node i (selfDual k v)‖ = ‖DualityComponents.node i v‖ := by
  rw [node_selfDual, norm_selfDual]

theorem antiSelfDual_proj (x : Spin4 × GaugeGroup) :
    antiSelfDual (proj x) = DualityComponents.rotMapAnti (Spin4.rot x.1, GaugeGroup.ad x.2) := by
  rw [antiSelfDual_apply, rot_proj, adGauge_proj]

theorem antiSelfDual_eq (k : SpinGaugeGroup) :
    antiSelfDual k = DualityComponents.mapG (adGauge k) * DualityComponents.rotAnti (rot k) := rfl

theorem antiSelfDual_spin (s : Spin4) :
    antiSelfDual (spin s) = DualityComponents.rotAnti (Spin4.rot s) := by
  rw [antiSelfDual_eq, adGauge_spin, rot_spin, map_one, one_mul]

theorem antiSelfDual_of_rot_eq_one {k : SpinGaugeGroup} (h : rot k = 1) :
    antiSelfDual k = DualityComponents.mapG (adGauge k) := by
  rw [antiSelfDual_eq, h, map_one, mul_one]

theorem antiSelfDual_gauge (g : GaugeGroup) :
    antiSelfDual (gauge g) = DualityComponents.mapG (GaugeGroup.ad g) := by
  rw [antiSelfDual_of_rot_eq_one (rot_gauge g), adGauge_gauge]

theorem antiSelfDual_gauge_apply (g : GaugeGroup) (v : DualityComponents GaugeAlgebra) (i : Fin 3) :
    antiSelfDual (gauge g) v i = GaugeGroup.ad g (v i) := by
  rw [antiSelfDual_gauge, DualityComponents.mapG_coord]

theorem antiSelfDual_circle (z : Circle) :
    antiSelfDual (gauge (GaugeGroup.circle z)) = 1 := by
  rw [antiSelfDual_gauge, GaugeGroup.ad_circle, map_one]

theorem antiSelfDual_triFlip : antiSelfDual (gauge GaugeGroup.triFlip) = 1 := by
  rw [antiSelfDual_gauge, GaugeGroup.ad_triFlip, map_one]

theorem norm_antiSelfDual (k : SpinGaugeGroup) (v : DualityComponents GaugeAlgebra) :
    ‖antiSelfDual k v‖ = ‖v‖ :=
  DualityComponents.norm_rotMapAnti_ad (rot k) (adj k) v

theorem inner_antiSelfDual (k : SpinGaugeGroup) (v w : DualityComponents GaugeAlgebra) :
    ⟪antiSelfDual k v, antiSelfDual k w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (antiSelfDual k)).mp (norm_antiSelfDual k) v w

theorem node_antiSelfDual (k : SpinGaugeGroup) (i : Node) (v : DualityComponents GaugeAlgebra) :
    DualityComponents.node i (antiSelfDual k v) = antiSelfDual k (DualityComponents.node i v) :=
  DualityComponents.node_rotMapAnti_ad (rot k) (adj k) i v

theorem norm_node_antiSelfDual (k : SpinGaugeGroup) (i : Node) (v : DualityComponents GaugeAlgebra) :
    ‖DualityComponents.node i (antiSelfDual k v)‖ = ‖DualityComponents.node i v‖ := by
  rw [node_antiSelfDual, norm_antiSelfDual]

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
