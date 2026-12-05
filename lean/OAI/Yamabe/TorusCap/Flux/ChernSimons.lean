module

public import OAI.Yamabe.TorusCap.Flux.BoundaryIntegrals
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.Manifolds.Orientation.TopForms
import OAI.Yamabe.TorusCap.Hexagonal.HexagonalIntegral
import OAI.Yamabe.TorusCap.FluxCurvature
import OAI.Yamabe.Clutching.CharacteristicForms
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.TorusFlat

namespace OAI

/-! Agreement with the integrated Chern–Simons form. -/

public section
namespace Yamabe.TorusCap.Flux

open Set Manifolds Monopole Clutching
open scoped Yamabe.NormedInstances RealInnerProductSpace

set_option maxSynthPendingDepth 8

lemma boundaryHessian_curl (t : TorusAngles) (u : Tor3 → TangentialFiber) (y : Tor3) (i : Fin 3) :
    (boundaryHessian t u y).connection i =
      (nablaTangentialFiber t (i+1) u y).connection (i+2) - (nablaTangentialFiber t (i+2) u y).connection (i+1) := by
  fin_cases i <;>
    simp [boundaryHessian, Fin.sum_univ_succ, TangentialFiber.a_sym] <;> abel

lemma boundaryHessian_curl_zero (u : Tor3 → TangentialFiber) (y : Tor3) (i : Fin 3) :
    (boundaryHessian 0 u y).connection i =
      (sliceDerivative (i+1) u y).connection (i+2) - (sliceDerivative (i+2) u y).connection (i+1) := by
  simp [boundaryHessian_curl, nablaTangentialFiber]

theorem cs_e_eq_chargeD (u : TangentialTrace) (hu : Smooth 1 u)
    (A : Connection Tor3 AdjointGaugeGroup)
    (ha : ∀ y j, A y (Hexagonal.e j) = (u y).connection j) (i : Node) (y : Tor3) :
    chernSimons 1 0 A i y Hexagonal.e = chargeD u i y := by
  have h : A = sliceConnection u := funext fun x => Hexagonal.clm_ext fun j =>
    (ha x j).trans (sliceConnection_e u x j).symm
  have hA : (1 : Bundle Tor3 AdjointGaugeGroup).SmoothConnectionWithin 1 A univ y := by
    have tb : tangentBundle Tor3 = 1 := tangentBundle_torus
    rw [Bundle.smoothConnectionWithin_one_iff, tb, h]
    exact hu.clm sliceConnectionLinear y
  have hc (j) :
      ⟪GaugeAlgebra.node i ((boundaryHessian 0 u y).connection j), GaugeAlgebra.node i ((u y).connection j)⟫ =
        chargePairing i ((u y).connection j)
          (exteriorDerivativeWithin (fun x => Alternating.of1 (A x)) univ y ![Hexagonal.e (j+1), Hexagonal.e (j+2)]) := by
    rw [cwPair_apply, h, ← exteriorDerivative, dr_sliceConnection hu, ← boundaryHessian_curl_zero, real_inner_comm]
  rw [chernSimons, chernSimonsWithin_triv_eval (mem_univ y) uniqueDiffOnLeaves_univ hA i Hexagonal.e]
  dsimp only
  simp only [ha]
  rw [chargeD, Fin.sum_univ_three, hc, hc, hc, ← cwPair_ad, adj_bracket_eq]
  rfl

theorem int_cs_eq_charge (u : TangentialTrace) (hu : Smooth 1 u)
    (A : Connection Tor3 AdjointGaugeGroup)
    (ha : ∀ y j, A y (Hexagonal.e j) = (u y).connection j) (i : Node) :
    threeTorusOrientation.integralForm univ (chernSimons 1 0 A i) = charge u i := by
  simp only [orientTor3_intF, cs_e_eq_chargeD u hu A ha, charge]

end Yamabe.TorusCap.Flux

end

end OAI
