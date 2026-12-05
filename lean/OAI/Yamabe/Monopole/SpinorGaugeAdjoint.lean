module
public import OAI.Yamabe.Monopole.SpinorGaugeLie
public import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint

namespace OAI

/-! # Gauge covariance of the infinitesimal action -/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds

theorem gauge_act (g : GaugeGroup) (x : GaugeAlgebra) (v : Spinor) :
    gauge g (act x v) = act (GaugeGroup.ad g x) (gauge g v) := by
  have h := gauge.dLie_Ad g x
  rw [dLie_gauge, Lie.Ad_gl] at h
  change _ = act (Lie.Ad GaugeGroup g x) _
  rw [h]
  change _ = gauge g (act x ((gauge g).symm (gauge g v)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem gauge_herm (g : GaugeGroup) (x : GaugeAlgebra) (v : Spinor) :
    gauge g (herm x v) = herm (GaugeGroup.ad g x) (gauge g v) := by
  rw [herm_def, gauge_smul, gauge_act, herm_def]

end Yamabe.Monopole.Spinor

end

end OAI
