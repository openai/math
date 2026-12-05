module
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Monopole.AdjointFactors

namespace OAI

/-!
# Pointwise fixed vectors for a simple node

Used to exclude a vanishing trilinear field: the C node fixes such a
spinor pointwise, so if curvature on the RHS were equivariantly obtained
from just this spinor (as for solutions without perturbation), its
C component would vanish.
-/

public section
noncomputable section
namespace Yamabe.Monopole
open scoped Yamabe.NormedInstances

private theorem Sp1.zero_of_ad_fixed (v : ImaginaryQuaternion) (h : ∀ g, Sp1.ad g v = v) : v = 0 := by
  by_contra hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hw' (g) : Sp1.ad g w = w := by unfold w; rw [map_smul, h]
  obtain ⟨g, hg⟩ := Sp1.exists_ad_Z hw
  have we : ImaginaryQuaternion.Z = w := (Sp1.ad g).injective (hg.trans (hw' g).symm)
  have wz : -w = w := by
    calc
      _ = Sp1.ad Sp1.j w := by rw [← we, Sp1.ad_j_Z]
      _ = _ := hw' _
  have e : (2 : ℝ) • w = 0 := by
    rw [two_smul]
    exact (congrArg (· + w) wz.symm).trans (neg_add_cancel w)
  rw [(smul_eq_zero.mp e).resolve_left (by norm_num), norm_zero] at hw
  exact zero_ne_one hw

namespace SpinGaugeGroup

theorem pos_node_C_fixed (s : Sp1) {v : Spinor} (hv : Spinor.tri v = 0) :
    pos (gauge (GaugeGroup.node 2 s)) v = v := by
  rw [pos_gauge, ← Spinor.tri_add_charged v, hv, zero_add, Spinor.gauge_C_charged]

theorem selfDual_node_zero_of_fixed (i : Fin 3) (u : DualityComponents GaugeAlgebra)
    (h : ∀ s, selfDual (gauge (GaugeGroup.node i s)) u = u) :
    DualityComponents.node (some i) u = 0 := by
  refine DualityComponents.ext fun j => ?_
  rw [DualityComponents.node_apply, DualityComponents.zero_apply, ← GaugeAlgebra.incl_pr]
  have hp : GaugeAlgebra.pr i (u j) = 0 := by
    refine Sp1.zero_of_ad_fixed _ fun s => ?_
    calc
      _ = GaugeAlgebra.pr i (selfDual (gauge (GaugeGroup.node i s)) u j) := by
        rw [selfDual_gauge_apply, GaugeGroup.pr_ad, GaugeGroup.adNode_node]
      _ = _ := by rw [h]
  rw [hp, map_zero]

end SpinGaugeGroup
end Yamabe.Monopole

end

end

end OAI
