module

public import OAI.Yamabe.TorusCap.BoundaryFieldOps
public import OAI.Yamabe.TorusCap.Boundary.GaugeOn
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge

open Manifolds Monopole Collar Set Filter Topology

open Bundle

private theorem via_connection {θ : TorusAngles} {i : Fin 3} {y : Tor3}
    {A : Connection Tor3 GaugeGroup} (h : A y (Hexagonal.e i) = (flatReference θ).connection i)
    (v : Tor3 → TangentialFiber) :
    nablaTangentialFiber θ i v y =
      (1 : VectorBundle Tor3 TangentialFiber).covariantDerivativeWithin (Connection.push TangentialFiber.uniformAct A) v univ y (Hexagonal.e i) := by
  rw [one_covariantDerivativeWithin, add_apply, ContinuousLinearMap.flip_apply,
    Connection.push_apply, ContinuousLinearMap.comp_apply, h, TangentialFiber.dLie_uniformAct]
  rfl

public theorem nablaTangentialFiber_onGauge {u : Tor3 → GaugeGroup} {θ φ : TorusAngles}
    (hu : Smooth 1 u)
    (href : onGauge u (fun _ => flatReference θ) = fun _ => flatReference φ)
    (i : Fin 3) {v : Tor3 → TangentialFiber} (hv : Smooth 1 v) (y : Tor3) :
    nablaTangentialFiber φ i (fun z => TangentialFiber.uniformAct (u z) (v z)) y =
      TangentialFiber.uniformAct (u y) (nablaTangentialFiber θ i v y) := by
  let coordinate : TangentFiber Tor3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp Hexagonal.hex.toContinuousLinearMap
  let A : Connection Tor3 GaugeGroup := fun _ => coordinate.smulRight ((flatReference θ).connection i)
  have h : A y (Hexagonal.e i) = (flatReference θ).connection i := by simp [A, coordinate, Hexagonal.hex_e]
  let A' := (1 : Bundle Tor3 GaugeGroup).gaugeWithin 1 u A univ
  have h' : A' y (Hexagonal.e i) = (flatReference φ).connection i := by
    have he := onGauge_a u (fun _ => flatReference θ) y i
    rw [href] at he
    unfold A'
    rw [one_gaugeWithin, add_apply, ContinuousLinearMap.comp_apply, h]
    exact he.symm

  have hk (z) : (1 : Bundle Tor3 GaugeGroup).SmoothBundleMapWithin 1 1 u univ z :=
    smoothBundleMapWithin_one_left.mpr (smoothFrameWithin_one.mpr (hu z))
  have hku := (hk y).push TangentialFiber.uniformAct
  rw [push_one] at hku
  have heq : (1 : VectorBundle Tor3 TangentialFiber).gaugeWithin 1 (TangentialFiber.uniformAct ∘ u)
      (Connection.push TangentialFiber.uniformAct A) univ = Connection.push TangentialFiber.uniformAct A' := by
    funext z
    have h0 := gaugeWithin_push TangentialFiber.uniformAct (mem_univ z) uniqueDiffOnLeaves_univ (hk z) A
    rw [push_one] at h0
    exact h0

  rw [via_connection h', via_connection h, ← heq]
  exact DFunLike.congr_fun
    (covariantDerivativeWithin_gaugeWithin (A := Connection.push TangentialFiber.uniformAct A) (mem_univ y) uniqueDiffOnLeaves_univ
      rfl rfl hku (smoothSectionWithin_one.mpr (hv y))) (Hexagonal.e i)

end Yamabe.TorusCap.Boundary.TemporalGauge

end
end OAI
