module
public import OAI.Yamabe.Monopole.SpinGaugeAdjointDef
public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Monopole.GaugeGroupAd

namespace OAI

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped InnerProductSpace

theorem adGauge_adj (x : SpinGaugeGroup) : adGauge x = AdjointGaugeGroup.ad (adj x) := rfl

theorem last_adGauge (x : SpinGaugeGroup) (v : GaugeAlgebra) : GaugeAlgebra.last
    (adGauge x v) = GaugeAlgebra.last v :=
  AdjointGaugeGroup.last_ad _ _

theorem adGauge_circle_vec (x : SpinGaugeGroup) (v : ℝ) :
    adGauge x (GaugeAlgebra.circle v) = GaugeAlgebra.circle v := AdjointGaugeGroup.ad_circle_vec _ _

theorem norm_adGauge (x : SpinGaugeGroup) (v : GaugeAlgebra) : ‖adGauge x v‖ = ‖v‖ :=
    AdjointGaugeGroup.norm_ad _ _

theorem inner_adGauge (x : SpinGaugeGroup) (u v : GaugeAlgebra) :
    ⟪adGauge x u, adGauge x v⟫_ℝ = ⟪u, v⟫_ℝ := AdjointGaugeGroup.inner_ad _ _ _

theorem node_adGauge (x : SpinGaugeGroup) (i : Node) (v : GaugeAlgebra) :
    GaugeAlgebra.node i (adGauge x v) = adGauge x (GaugeAlgebra.node i v) := AdjointGaugeGroup.node_ad _ _ _

theorem adGauge_proj (x : Spin4 × GaugeGroup) : adGauge (proj x) = GaugeGroup.ad x.2 := by
  rw [adGauge_adj, adj_proj, AdjointGaugeGroup.ad_proj]

theorem adGauge_gauge (g : GaugeGroup) : adGauge (gauge g) = GaugeGroup.ad g := by
  rw [adGauge_adj, adj_gauge, AdjointGaugeGroup.ad_proj]

theorem adGauge_spin (s : Spin4) : adGauge (spin s) = 1 := by
  rw [adGauge_adj, adj_spin, map_one]

theorem dLie_adGauge (X : Lie SpinGaugeGroup) : adGauge.dLie X = GaugeAlgebra.bracket X.2 := by
  rw [adGauge, SmoothGroupHom.dLie_comp, dLie_adj, ← AdjointGaugeGroup.lie_ad]
  rfl

theorem lie_Ad (x : SpinGaugeGroup) (X : Lie SpinGaugeGroup) :
    Lie.Ad SpinGaugeGroup x X = (Lie.Ad SO4 (rot x) X.1, adGauge x X.2) := by
  apply Prod.ext
  · have := rot.dLie_Ad x X
    rw [dLie_rot] at this
    exact this
  · have := adj.dLie_Ad x X
    rw [dLie_adj] at this
    exact this

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
