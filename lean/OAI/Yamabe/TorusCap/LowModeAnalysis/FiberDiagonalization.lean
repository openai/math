module

public import OAI.Yamabe.TorusCap.LowModeAnalysis.ResonantIndices
public import OAI.Yamabe.TorusCap.ComplexAdjoint.Complex
public import OAI.Yamabe.TorusCap.LowModeAnalysis.Parallel
import OAI.Yamabe.TorusCap.LowModes.Action
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry
import OAI.Yamabe.Monopole.TorusLie
import OAI.Yamabe.Monopole.TorusMatter
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace OAI

/-!
# Fiber diagonalization for displacement

Each probe `i` reads a coordinate, diagonalizing the change `L` in the
boundary operator. At resonance we build dual modes: adjoint vectors
to coordinate evaluation, extended to parallel traces. They are actual
eigentraces for the boundary operator at every other reference.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.TorusCap.LowModeAnalysis.ModeTest
open Yamabe Monopole Manifolds
open Complex (I)
open scoped Real RealInnerProductSpace

public def coord : ModeTest → TangentialFiber →L[ℝ] ℂ
| .axial a => GaugeAlgebra.root a ∘L TangentialFiber.connectionComponent 0
| .transverse a => (ComplexAdjoint.root a).restrictScalars ℝ ∘L
    (ComplexAdjoint.mkL : _ →L[ℝ] _) ∘L (TangentialFiber.connectionComponent 1).prod (TangentialFiber.connectionComponent 2)
| .spin j => (Spinor.proj j).restrictScalars ℝ ∘L TangentialFiber.vL

public theorem coord_axial (a : Axis) (v : TangentialFiber) :
    (axial a).coord v = GaugeAlgebra.root a (v.connection 0) := by simp [coord]

public theorem coord_transverse (a : Axis) (v : TangentialFiber) :
    (transverse a).coord v = ComplexAdjoint.root a (ComplexAdjoint.mk (v.connection 1) (v.connection 2)) := by
  simp [coord, ComplexAdjoint.mkL_apply]

public theorem coord_spin (j : Weight) (v : TangentialFiber) :
    (spin j).coord v = v.spinor j := by simp [coord, Spinor.proj_apply]

/-- Boundary operator difference at displacement `d`. -/
private def L (d : TorusAngles) : TangentialFiber →L[ℝ] TangentialFiber :=
  TangentialFiber.sym 0 ∘L TangentialFiber.adjoint ((-4*π) • TorusAngles.lie d)

private theorem boundaryHessian_parallel {r : TorusAngles} {u : TangentialTrace} (hu : Parallel r u)
    (t : TorusAngles) (y : Tor3) :
    boundaryHessian t u y = L (t-r) (u y) := by
  have h (i) : nablaTangentialFiber t i u y = TangentialFiber.adjoint ((flatReference (t-r)).connection i) (u y) := by
    have hh := hu i y
    rw [nablaTangentialFiber, add_eq_zero_iff_eq_neg] at hh
    rw [map_sub, TangentialFiber.a_sub, Pi.sub_apply, map_sub, sub_apply, nablaTangentialFiber, hh, add_comm,
      ← sub_eq_add_neg]
  rw [boundaryHessian, Finset.sum_eq_single 0]
  · rw [h, a_center, Pi.single_eq_same]
    rfl
  · intro i _ hi
    simp [h, hi]
  · simp

private theorem L_symm (d : TorusAngles) (v w : TangentialFiber) :
    ⟪L d v, w⟫ = ⟪v, L d w⟫ := by
  simp only [L, ContinuousLinearMap.comp_apply]
  rw [TangentialFiber.inner_sym, TangentialFiber.inner_adjoint, neg_neg, ← TangentialFiber.sym_adjoint]

private theorem coord_ad (i : ModeTest) (d : TorusAngles) (v : TangentialFiber) :
    i.coord (TangentialFiber.adjoint (TorusAngles.lie d) v) = I * i.weight d * i.coord v := by
  cases i <;> simp only [coord_axial, coord_transverse, coord_spin, weight, ComplexAdjoint.root_mk,
    TangentialFiber.a_adjoint, TangentialFiber.v_adjoint, GaugeAlgebra.root_bracket_lift, Spinor.act_lie]
  ring

private theorem coord_L (i : ModeTest) (d : TorusAngles) (v : TangentialFiber) :
    i.coord (L d v) = (4 * π * i.shift d) • i.coord v := by
  rw [L, ContinuousLinearMap.comp_apply]
  have aux (k : ModeTest) (hs : k.shift = k.weight)
      (hc : ∀ w, k.coord (TangentialFiber.sym 0 w) = I * k.coord w) :
      k.coord (TangentialFiber.sym 0 (TangentialFiber.adjoint ((-4*π) • TorusAngles.lie d) v)) =
        (4 * π * k.shift d) • k.coord v := by
    rw [hc, map_smul, smul_apply, map_smul, coord_ad, hs, Complex.real_smul,
      Complex.real_smul]
    push_cast
    linear_combination -4 * (π : ℂ) * (k.weight d : ℂ) * k.coord v * Complex.I_sq
  cases i with
  | axial a => simp [coord_axial, TangentialFiber.a_sym, shift]
  | transverse a =>
      apply aux _ rfl
      intro w
      rw [coord_transverse, coord_transverse, ← smul_eq_mul, ← map_smul,
        ← ComplexAdjoint.mk_rot, TangentialFiber.a_sym]
      simp
  | spin j =>
      apply aux _ rfl
      intro w
      rw [coord_spin, coord_spin, TangentialFiber.v_sym, show (0 : Fin 3).succ = 1 from rfl,
        Spinor.cliff_one, Spinor.smul_apply]

private theorem inner_gauge (d : DiagonalTorus) (v w : TangentialFiber) :
    ⟪TangentialFiber.uniformAct (DiagonalTorus.gauge d) v, w⟫ =
      ⟪v, TangentialFiber.uniformAct (DiagonalTorus.gauge (d⁻¹)) w⟫ := by
  rw [← TangentialFiber.inner_uniformAct (DiagonalTorus.gauge d) v, map_inv, map_inv,
    show ∀ a : TangentialFiber ≃L[ℝ] TangentialFiber, a (a⁻¹ w) = w from fun a => a.apply_symm_apply w]

private theorem coord_gauge (i : ModeTest) (d : DiagonalTorus) (v : TangentialFiber) :
    i.coord (TangentialFiber.uniformAct (DiagonalTorus.gauge d) v) = (i.char d : ℂ) * i.coord v := by
  cases i with
  | axial a =>
      rw [coord_axial, coord_axial, TangentialFiber.a_uniformAct, char]
      simpa only [ComplexAdjoint.gauge_mk, ComplexAdjoint.root_mk, map_zero, mul_zero, add_zero] using
        ComplexAdjoint.root_gauge_gauge a d (ComplexAdjoint.mk (v.connection 0) 0)
  | transverse a =>
      rw [coord_transverse, coord_transverse, TangentialFiber.a_uniformAct, TangentialFiber.a_uniformAct,
        ← ComplexAdjoint.gauge_mk, ComplexAdjoint.root_gauge_gauge, char]
  | spin j =>
      rw [coord_spin, coord_spin, TangentialFiber.v_uniformAct, Spinor.gauge_gauge, char]

public theorem coord_zero {r : TorusAngles} {i : ModeTest} (hi : ¬ i.Resonant r)
    {u : TangentialTrace} (hu : Parallel r u) :
    i.coord (u 0) = 0 := by
  by_contra h
  apply hi
  apply Circle.ext
  apply mul_right_cancel₀ h
  rw [← coord_gauge, TangentialTrace.parallel_holonomy hu, Circle.coe_one, one_mul]

/-- A trace dual to coordinate evaluation at zero, and its shifted eigenvalue. -/
public theorem dual_mode {r : TorusAngles} {i : ModeTest} (hi : i.Resonant r) (k : ℂ) :
    ∃ m : TangentialTrace, Parallel r m ∧ (∀ v, ⟪v, m 0⟫ = ⟪i.coord v, k⟫) ∧
      ∀ t y, boundaryHessian t m y = (4 * π * i.shift (t-r)) • m y := by
  -- Base value fixed by holonomy.
  let v := i.coord.adjoint k
  have hv (w) : ⟪v, w⟫ = ⟪k, i.coord w⟫ := i.coord.adjoint_inner_left _ _
  have hf : TangentialFiber.uniformAct (DiagonalTorus.gauge r.diag) v = v := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gauge, hv, hv, coord_gauge, map_inv, show i.char r.diag = 1 from hi,
      inv_one, Circle.coe_one, one_mul]
  obtain ⟨m,hm,h0⟩ := TangentialTrace.parallel_exists hf
  refine ⟨m, hm, fun w => ?_, ?_⟩
  · rw [h0]
    exact i.coord.adjoint_inner_right _ _
  intro t y
  rw [boundaryHessian_parallel hm]

  -- Every transported value is an eigenvector (or zero).
  obtain ⟨d, hd⟩ : ∃ d, m y = TangentialFiber.uniformAct (DiagonalTorus.gauge d) v := by
    obtain ⟨x,rfl⟩ := torusQuotient_surjective y
    rw [← h0]
    exact ⟨_, TangentialTrace.parallel_transport hm x⟩
  have hx (w) : ⟪m y, w⟫ = ⟪k, (i.char (d⁻¹) : ℂ) * i.coord w⟫ := by
    rw [hd, inner_gauge, hv, coord_gauge]
  apply ext_inner_right ℝ
  intro w
  rw [L_symm, hx, coord_L, mul_smul_comm, real_inner_smul_right,
    real_inner_smul_left, hx]

end Yamabe.TorusCap.LowModeAnalysis.ModeTest

end

end OAI
