module
public import OAI.Yamabe.TorusCap.BoundaryFieldFiber
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Monopole.SpinorGauge

namespace OAI

/-! Linear gauge action on a fixed fiber. -/

public noncomputable section
namespace Yamabe.TorusCap.TangentialFiber

open Yamabe Monopole Manifolds

private def actL (g : GaugeGroup) : TangentialFiber →L[ℝ] TangentialFiber :=
  diag (Lie.Ad GaugeGroup g).toContinuousLinearMap (Spinor.gauge g).toContinuousLinearMap

private theorem actL_one (w) : actL 1 w = w := by
  apply ext <;> simp [actL]

private theorem actL_mul (g h w) : actL (g*h) w = actL g (actL h w) := by
  apply ext <;> simp [actL]

private def actE (g : GaugeGroup) : TangentialFiber ≃L[ℝ] TangentialFiber :=
  ContinuousLinearEquiv.equivOfInverse (actL g) (actL g⁻¹)
    (by intro w; rw [← actL_mul]; simp [actL_one])
    (by intro w; rw [← actL_mul]; simp [actL_one])

def uniformAct : GaugeGroup →G (TangentialFiber ≃L[ℝ] TangentialFiber) where
  toFun := actE
  map_one' := ContinuousLinearEquiv.ext (funext actL_one)
  map_mul' g h := ContinuousLinearEquiv.ext (funext (actL_mul g h))
  smooth' := by
    apply smooth_cle_iff.mpr
    have h := (Lie.Ad GaugeGroup).smooth.cle_coe.prodMk Spinor.gauge.smooth.cle_coe
    simpa only [Function.comp_def, diagL_apply] using! (smooth_iff.mpr diagL.contDiff).comp h

theorem uniformAct_clm (g) :
    (uniformAct g).toContinuousLinearMap =
    diag (Lie.Ad GaugeGroup g).toContinuousLinearMap (Spinor.gauge g).toContinuousLinearMap := by rfl

@[simp] theorem a_uniformAct (g w i) :
    (uniformAct g w).connection i = Lie.Ad GaugeGroup g (w.connection i) := by
  change ((uniformAct g).toContinuousLinearMap w).connection i = _
  rw [uniformAct_clm, a_diag]; rfl

@[simp] theorem v_uniformAct (g w) :
    (uniformAct g w).spinor = Spinor.gauge g w.spinor := by
  change ((uniformAct g).toContinuousLinearMap w).spinor = _
  rw [uniformAct_clm, v_diag]; rfl

end Yamabe.TorusCap.TangentialFiber

end

end OAI
