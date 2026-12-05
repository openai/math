module
public import OAI.Yamabe.Monopole.SpinorLiftLie
public import OAI.Yamabe.Monopole.GaugeAd
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint

namespace OAI

/-! # Gauge covariance of the infinitesimal action -/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds

theorem gaugeLift_act (g : CoveringGaugeGroup) (x : GaugeAlgebra) (v : Spinor) :
    gaugeLift g (act x v) = act (CoveringGaugeGroup.ad g x) (gaugeLift g v) := by
  have h := gaugeLift.dLie_Ad g x
  rw [dLie_gaugeLift, Lie.Ad_gl] at h
  change _ = act (Lie.Ad CoveringGaugeGroup g x) _
  rw [h]
  change _ = gaugeLift g (act x ((gaugeLift g).symm (gaugeLift g v)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem gaugeLift_herm (g : CoveringGaugeGroup) (x : GaugeAlgebra) (v : Spinor) :
    gaugeLift g (herm x v) = herm (CoveringGaugeGroup.ad g x) (gaugeLift g v) := by
  rw [herm_def, gaugeLift_smul, gaugeLift_act, herm_def]

end Yamabe.Monopole.Spinor

end

end OAI
