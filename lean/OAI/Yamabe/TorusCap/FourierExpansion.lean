module
public import OAI.Yamabe.TorusCap.FourierSymbol
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceFourier
import OAI.Yamabe.Boundary.TraceRegular
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Physical-space interpretation of the block symbols

The differential operators are constant-coefficient, so follow by the
Hartley coefficient derivative formula and linearity. For `TangentialTrace.grad` we
first construct a bounded map by its block symbol using the first-order
estimate, then identify it by Fourier uniqueness.
-/

noncomputable section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 8

namespace FourierIdentities

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (C : Fin 3 → E →L[ℝ] F) (A : Fin 3 → E →L[ℝ] E)
  {u : Tor3 → E}

omit [FiniteDimensional ℝ E] in
private theorem continuous_covDer (hu : Smooth 1 u) (L : E →L[ℝ] E) (i) :
    Continuous (fun y => sliceDerivative i u y + L (u y)) :=
  (continuous_sliceDerivative hu i).add (L.continuous.comp hu.continuous)

private theorem cf_covDer (hu : Smooth 1 u) (L : E →L[ℝ] E) (i) (k) :
    cfPair (fun y => sliceDerivative i u y + L (u y)) k =
      (freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map L : CoefficientPair E →L[ℝ] CoefficientPair E) (cfPair u k) := by
  change cfPair (sliceDerivative i u + fun y => L (u y)) k = _
  have h : Continuous (fun y => L (u y)) := L.continuous.comp hu.continuous
  rw [cfPair_add (continuous_sliceDerivative hu i) h,
    cfPair_sliceDerivative hu, cfPair_clm hu.continuous]
  simp

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
private theorem continuous_contract (hu : Smooth 1 u) :
    Continuous (fun y => ∑ i, C i (sliceDerivative i u y + A i (u y))) :=
  continuous_finsetSum _ fun i _ => (C i).continuous.comp (continuous_covDer hu _ i)

private theorem cf_contract (hu : Smooth 1 u) (k) :
    cfPair (fun y => ∑ i, C i (sliceDerivative i u y + A i (u y))) k =
      (∑ i, CoefficientPair.map (C i) ∘L (freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (A i))) (cfPair u k) := by
  have he : (fun y => ∑ i, C i (sliceDerivative i u y + A i (u y))) =
      ∑ i, (fun y => C i (sliceDerivative i u y + A i (u y))) :=
    funext fun y => by rw [Finset.sum_apply]
  rw [sum_apply, he, cfPair_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [cfPair_clm (continuous_covDer hu (A i) i), cf_covDer hu,
      ContinuousLinearMap.comp_apply]
  · exact fun i _ => (C i).continuous.comp (continuous_covDer hu _ i)

end

public theorem cfPair_nablaTangentialFiber {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (t i k) :
    cfPair (nablaTangentialFiber t i u) k = nablaBlock t k i (cfPair u k) :=
  cf_covDer hu (TangentialFiber.adjoint ((flatReference t).connection i)) i k

public theorem cfPair_boundaryHessian {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (t k) :
    cfPair (boundaryHessian t u) k = hessianBlock t k (cfPair u k) :=
  cf_contract TangentialFiber.sym (fun i => TangentialFiber.adjoint ((flatReference t).connection i)) hu k

public theorem cfPair_boundaryDiv {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (t k) :
    cfPair (boundaryDiv t u) k = divBlock t k (cfPair u k) := by
  unfold boundaryDiv
  simp only [← TangentialFiber.connectionComponent_apply]
  exact cf_contract TangentialFiber.connectionComponent (fun i => TangentialFiber.adjoint ((flatReference t).connection i)) hu k

end FourierIdentities

namespace BoundaryFiber.HodgeIdentities

open TorusCap.FourierIdentities

public theorem cfPair_nabla {u : Tor3 → BoundaryFiber} (hu : Smooth 1 u) (t i k) :
    cfPair (nabla t i u) k = nablaBlock t k i (cfPair u k) :=
  cf_covDer hu (ad ((flatReference t).connection i)) i k

public theorem cfPair_boundaryHessian {u : Tor3 → BoundaryFiber} (hu : Smooth 1 u) (t k) :
    cfPair (boundaryHessian t u) k = hessianBlock t k (cfPair u k) :=
  cf_contract sym (fun i => ad ((flatReference t).connection i)) hu k

public theorem continuous_boundaryHessian {u : Tor3 → BoundaryFiber} (hu : Smooth 1 u) (t) :
    Continuous (boundaryHessian t u) :=
  continuous_contract sym (fun i => ad ((flatReference t).connection i)) hu

end BoundaryFiber.HodgeIdentities

namespace TangentialTrace.FourierCoordinates

open TorusCap.FourierIdentities

public theorem cfPair_eq_block (u : TangentialTrace) (k) : cfPair u k = block k u := by
  rw [← eval_coeTrace]
  rw [cfPair_eval (by simpa using ord)]
  simp [block]

public theorem ext_block {u v : TangentialTrace} (h : ∀ k, block k u = block k v) : u = v := by
  apply coeTrace.injective
  apply Modes.ext_block
  simpa [block] using h

private theorem ok (t) : Modes.symbolOK (gradBlock t)
    (((gaugeOrder + 2 : ℕ) : ℝ) - 1 / 2 - (((gaugeOrder + 1 : ℕ) : ℝ) - 1 / 2)) := by
  have e : (((gaugeOrder + 2 : ℕ) : ℝ) - 1 / 2 - (((gaugeOrder + 1 : ℕ) : ℝ) - 1 / 2)) = 1 := by
    push_cast
    ring
  rw [e]
  obtain ⟨C, _, h⟩ := gradBlock_bound t
  exact ⟨gradBlock_swap t, C, fun k => by simpa only [Sobolev.frequencyWeight_one] using h k⟩

private def gradient (t : TorusAngles) : Trace (gaugeOrder + 2) GaugeAlgebra →L[ℝ] TangentialTrace :=
  coeTrace.symm.toContinuousLinearMap ∘L Modes.mult _ (ok t)

private theorem block_gradient (t k ξ) :
    block k (gradient t ξ) = gradBlock t k (Modes.block k ξ) := by
  simp [gradient, block]

private theorem isGrad_gradient (t) : IsGrad t (gradient t) := by
  intro ξ y
  have hs : Smooth 1 ξ.eval := by
    have h : Smooth 1 (fun p : Trace (gaugeOrder + 2) GaugeAlgebra × Tor3 => p.1.eval p.2) := by
      simpa only [Nat.cast_one] using
        (Trace.smooth_eval_joint (E := GaugeAlgebra) (m := gaugeOrder + 2) (k := 1)
          (by norm_num [gaugeOrder, Gauge.baseOrder_eq]))
    have hs : Smooth 1 (fun y : Tor3 => (ξ, y)) := smooth_const.prodMk smooth_id
    have hc := h.comp hs
    exact hc
  let A (i) := GaugeAlgebra.bracket ((flatReference t).connection i)
  have h : ⇑(gradient t ξ) =
      fun y => ∑ i, TangentialFiber.vec i (sliceDerivative i ξ.eval y + A i (ξ.eval y)) := by
    apply cfPair_ext (gradient t ξ).continuous (continuous_contract TangentialFiber.vec A hs)
    intro k
    have ord' : 3 / 2 < ((gaugeOrder + 2 : ℕ) : ℝ) - 1 / 2 := by
      norm_num [gaugeOrder, Gauge.baseOrder_eq]
    rw [cfPair_eq_block, block_gradient, cf_contract TangentialFiber.vec A hs, cfPair_eval ord']
    rfl
  rw [h]
  simp [A, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]

public theorem isGrad_grad (t) : IsGrad t (grad t) :=
  isGrad_grad_of_exists t ⟨gradient t, isGrad_gradient t⟩

public theorem block_grad (t k ξ) :
    block k (grad t ξ) = gradBlock t k (Modes.block k ξ) := by
  have he : grad t ξ = gradient t ξ := by
    apply TangentialTrace.ext
    intro y
    have h := isGrad_grad t ξ y
    have h' := isGrad_gradient t ξ y
    exact TangentialFiber.ext (fun i => (h.1 i).trans (h'.1 i).symm) (h.2.trans h'.2.symm)
  rw [he, block_gradient]

end TangentialTrace.FourierCoordinates

namespace FullTrace.FourierCoordinates

public theorem block_tan (k u) :
    TangentialTrace.block k (tan u) = CoefficientPair.map BoundaryFiber.tanL (Modes.block k u) := by
  simp [tan, TangentialTrace.block, Modes.block_map]

public theorem block_ofTan (k u) :
    Modes.block k (ofTan u) = CoefficientPair.map BoundaryFiber.ofTan (TangentialTrace.block k u) := by
  simp [ofTan, TangentialTrace.block, Modes.block_map]

public theorem block_reflect (k u) :
    Modes.block k (reflect u) = CoefficientPair.map BoundaryFiber.reflect (Modes.block k u) :=
  Modes.block_map k _ _

end FullTrace.FourierCoordinates

end Yamabe.TorusCap

end

end OAI
