module

public import OAI.Yamabe.TorusCap.BoundaryFieldOps
public import OAI.Yamabe.TorusCap.BoundaryFieldTrace
public import OAI.Yamabe.TorusCap.BoundaryFieldAction
public import OAI.Yamabe.Monopole.TorusCentralizers
import OAI.Yamabe.TorusCap.LowModeAnalysis.Axial
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry
import OAI.Yamabe.Monopole.TorusExp
import OAI.Yamabe.Manifolds.TorusBasic

namespace OAI

/-!
# Holonomy and parallel traces

Lift the equation to Euclidean coordinates. The axial generator there is
`A t = TangentialFiber.adjoint (2π • lie t)`, so parallel transport is `exp (x₀ • A t)`.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.TorusCap.LowModeAnalysis
open scoped Real ContDiff
open Yamabe Monopole Manifolds NormedSpace

private def A (t : TorusAngles) : TangentialFiber →L[ℝ] TangentialFiber :=
  TangentialFiber.adjoint ((2*π) • TorusAngles.lie t)

private theorem gen (t : TorusAngles) (i : Fin 3) :
    TangentialFiber.adjoint ((flatReference t).connection i) = -(Hexagonal.e i 0 • A t) := by
  simp only [a_center, A]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · rw [show Hexagonal.e 0 0 = 2 by rw [Hexagonal.e_zero]; rfl]
    rw [Pi.single_eq_same, map_smul, map_smul, smul_smul, ← neg_smul]
    ring_nf
  · simp [Hexagonal.e_one]
  · simp [Hexagonal.e_two]

private theorem hex_all (L : (Fin 3 → ℝ) →L[ℝ] TangentialFiber) (w : TangentialFiber) :
    (∀ i, L (Hexagonal.e i) = Hexagonal.e i 0 • w) ↔ ∀ v, L v = v 0 • w := by
  refine ⟨?_, fun h i => h _⟩
  intro h v
  have hv : v = ∑ i, Hexagonal.hex v i • Hexagonal.e i := by
    apply Hexagonal.hex.injective
    ext j
    simp [Hexagonal.hex_e, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, h, Pi.smul_apply, smul_assoc]

private theorem parallel_iff (t : TorusAngles) (u : Tor3 → TangentialFiber) :
    Parallel t u ↔ ∀ x v, fderiv ℝ (u ∘ torusQuotient) x v = v 0 • A t (u (torusQuotient x)) := by
  rw [Parallel, forall_comm, (torusQuotient_surjective (ι := Fin 3)).forall]
  refine forall_congr' fun x => ?_
  rw [← hex_all]
  refine forall_congr' fun i => ?_
  rw [nablaTangentialFiber, gen, sliceDerivative_twrap, neg_apply, smul_apply,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem exp_A (t : TorusAngles) (v : TangentialFiber) :
    exp (A t) v = TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) v := by
  rw [← t.exp_lie, TangentialFiber.uniformAct.map_exp]
  change _ = (Lie.exp (TangentialFiber ≃L[ℝ] TangentialFiber) _).toContinuousLinearMap v
  rw [Lie.exp_gl, TangentialFiber.dLie_uniformAct]
  rfl

public theorem parallel_transport {t : TorusAngles} {u : TangentialTrace} (h : Parallel t u)
    (x : Fin 3 → ℝ) :
    u (fun i => ↑(x i)) =
      TangentialFiber.uniformAct (DiagonalTorus.gauge ((x 0 • t : TorusAngles).diag)) (u 0) := by
  have hd := (contDiff_lift_of_smooth u.smooth).differentiable (by simp)
  have hx := axial_transport (A t) _ hd ((parallel_iff t u).mp h) x
  have hA : A (x 0 • t) = x 0 • A t := by
    rw [A, A, map_smul TorusAngles.lie, smul_comm (2*π), map_smul]
  rw [← hA, exp_A, Function.comp_apply, Function.comp_apply, torusQuotient_zero] at hx
  exact hx

public theorem parallel_transport_exists (t : TorusAngles) (y : Tor3) :
    ∃ g : GaugeGroup, ∀ u : TangentialTrace, Parallel t u → u y = TangentialFiber.uniformAct g (u 0) := by
  obtain ⟨x,rfl⟩ := torusQuotient_surjective y
  exact ⟨_, fun u h => parallel_transport h x⟩

public theorem parallel_holonomy {t : TorusAngles} {u : TangentialTrace} (h : Parallel t u) :
    TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) (u 0) = u 0 := by
  have hzero : (fun _ => ↑(1 : ℝ) : Tor3) = 0 := by ext; simp
  simpa only [hzero, one_smul] using (parallel_transport h (fun _ => 1)).symm

public theorem parallel_exists {t : TorusAngles} {v : TangentialFiber}
    (h : TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) v = v) :
    ∃ u : TangentialTrace, Parallel t u ∧ u 0 = v := by
  rw [← exp_A] at h
  obtain ⟨f,h0,hd,hf⟩ := axial_exists (A t) v h
  obtain ⟨u,rfl⟩ := TangentialTrace.exists_of_smooth (f := f)
    (smooth_via_torus_iff.mpr (smooth_iff.mpr hd))
  exact ⟨u, (parallel_iff _ _).mpr hf, h0⟩

end Yamabe.TorusCap.LowModeAnalysis

end
end OAI

namespace OAI

/-! Pointwise parallel transport for soft traces. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.TangentialTrace
open Yamabe.Monopole Yamabe.Manifolds

public theorem parallel_transport {t : TorusAngles} {u : TangentialTrace} (h : Parallel t u)
    (x : Fin 3 → ℝ) :
    u (fun i => ↑(x i)) =
      TangentialFiber.uniformAct (DiagonalTorus.gauge ((x 0 • t : TorusAngles).diag)) (u 0) :=
  LowModeAnalysis.parallel_transport h x

public theorem parallel_transport_exists (t : TorusAngles) (y : Tor3) :
    ∃ g : GaugeGroup, ∀ u : TangentialTrace, Parallel t u → u y = TangentialFiber.uniformAct g (u 0) :=
  LowModeAnalysis.parallel_transport_exists t y

public theorem parallel_holonomy {t : TorusAngles} {u : TangentialTrace} (h : Parallel t u) :
    TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) (u 0) = u 0 :=
  LowModeAnalysis.parallel_holonomy h

public theorem parallel_exists {t : TorusAngles} {v : TangentialFiber}
    (h : TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) v = v) :
    ∃ u : TangentialTrace, Parallel t u ∧ u 0 = v :=
  LowModeAnalysis.parallel_exists h

end Yamabe.TorusCap.TangentialTrace

end OAI
