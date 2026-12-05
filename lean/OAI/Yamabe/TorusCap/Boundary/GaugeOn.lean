module

public import OAI.Yamabe.TorusCap.Boundary.GaugeOnData
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-! Group law for raw boundary gauge action. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Manifolds Monopole
open scoped Yamabe.NormedInstances LieCharts

lemma onGauge_sub (g : Tor3 → GaugeGroup) (u v : Tor3 → TangentialFiber) (y : Tor3) :
    onGauge g u y - onGauge g v y = TangentialFiber.uniformAct (g y) (u y - v y) := by
  apply TangentialFiber.ext
  · intro i
    rw [TangentialFiber.a_sub, Pi.sub_apply, onGauge_a, onGauge_a, TangentialFiber.a_uniformAct,
      TangentialFiber.a_sub, Pi.sub_apply, map_sub, add_sub_add_right_eq_sub]
  · rw [TangentialFiber.v_sub, onGauge_v, onGauge_v, TangentialFiber.v_uniformAct, TangentialFiber.v_sub, map_sub]

lemma onGauge_one (u : Tor3 → TangentialFiber) : onGauge 1 u = u := by
  funext y
  apply TangentialFiber.ext
  · intro i
    rw [onGauge_a]
    simp only [Pi.one_apply, map_one, Lie.logDerivative, diff_const, zero_apply, add_zero]
    rfl
  · rw [onGauge_v, Pi.one_apply, map_one]; rfl

lemma onGauge_mul {g h : Tor3 → GaugeGroup} (hg : Smooth 1 g) (hh : Smooth 1 h) (u) :
    onGauge (g*h) u = onGauge g (onGauge h u) := by
  funext y
  apply TangentialFiber.ext
  · intro i
    simp only [onGauge_a, Pi.mul_apply, mul_inv_rev]
    rw [Lie.logDerivative_mul_apply (hh y).ginv (hg y).ginv, inv_inv, map_mul, map_add, ← add_assoc]
    rfl
  · rw [onGauge_v, onGauge_v, onGauge_v, Pi.mul_apply, map_mul]; rfl

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
