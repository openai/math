module

public import OAI.Yamabe.TorusCap.Flux.Cubic
public import OAI.Yamabe.TorusCap.Flux.Reference
public import OAI.Yamabe.TorusCap.TangentialTrace.Components
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.TorusCap.LowModeAnalysis.Parallel
import OAI.Yamabe.Monopole.GaugeBracket
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry
import OAI.Yamabe.Monopole.SpinorGaugeAdjoint

namespace OAI

/-!
# Identities for the total boundary flux

* Recentering around the axial reference displays the total flux as the
  sum of Hessian energy and the cubic on *centered* fields.
* On parallel modes the cubic is point-independent with parallel gradient.

With these inputs the main estimates will follow from soft finite-dimensional
analysis together with spectral information on the hard energy.
-/

public section
noncomputable section

namespace Yamabe.TorusCap.Flux.SpectralBounds

open Manifolds Monopole MeasureTheory
open scoped RealInnerProductSpace Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-!
## Total boundary flux and its nonlinear term

The reweighting argument lets us work with a single total flux. Its nonlinear
part is purely cubic with no derivatives. We realize this cubic as a
trilinear form on tangential fields.
-/

section Tri

@[expose] def total (u : TangentialTrace) : ℝ := (∑ i, charge u i) / 2 + spin u

@[simp] theorem total_referenceTrace (t : TorusAngles) : total (referenceTrace t) = 0 := by simp [total]

open ContinuousLinearMap

/-- Quadratic term of tangential Dirac. -/
def nonlin : TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] Spinor :=
  ∑ i, (compL ℝ TangentialFiber TangentialFiber Spinor (TangentialFiber.vL ∘L TangentialFiber.sym i)) ∘L TangentialFiber.adjoint ∘L TangentialFiber.connectionComponent i

theorem nonlin_eq (x y : TangentialFiber) :
    nonlin x y = ∑ i, (TangentialFiber.sym i (TangentialFiber.adjoint (x.connection i) y)).spinor := by
  simp only [nonlin, sum_apply, ContinuousLinearMap.comp_apply, compL_apply,
    TangentialFiber.connectionComponent_apply, TangentialFiber.vL_apply]

theorem nonlin_matter (x y : TangentialFiber) :
    nonlin x y =
      ∑ i, Spinor.cliff (E4.basis i.succ) (Spinor.act (x.connection i) y.spinor) := by
  simp [nonlin_eq]

theorem dirac_eq (u : TangentialTrace) (y : Tor3) :
    dirac u y = (boundaryHessian 0 u y).spinor + nonlin (u y) (u y) := by
  simp [dirac, boundaryHessian, nablaTangentialFiber, nonlin_eq, Finset.sum_add_distrib]

private def triOf {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] V) (c : TangentialFiber →L[ℝ] V) :
    TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] ℝ :=
  let ip : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let f : V →L[ℝ] TangentialFiber →L[ℝ] ℝ := (compL ℝ TangentialFiber V ℝ).flip c ∘L ip
  compL ℝ TangentialFiber V _ f ∘L b

def tri : TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] ℝ :=
  (2 : ℝ) • triOf (GaugeAlgebra.bracket.bilinearComp (TangentialFiber.connectionComponent 0) (TangentialFiber.connectionComponent 1)) (TangentialFiber.connectionComponent 2)
    + triOf nonlin TangentialFiber.vL

theorem tri_eq (x y z : TangentialFiber) :
    tri x y z =
      2 * ⟪GaugeAlgebra.bracket (x.connection 0) (y.connection 1), z.connection 2⟫ + ⟪nonlin x y, z.spinor⟫ := by
  rw [← TangentialFiber.connectionComponent_apply, ← TangentialFiber.connectionComponent_apply, ← TangentialFiber.connectionComponent_apply, ← TangentialFiber.vL_apply]
  rfl

@[expose] def cubic (x : TangentialFiber) : ℝ := tri x x x

theorem cubic_eq (x : TangentialFiber) :
    cubic x =
      2 * ⟪GaugeAlgebra.bracket (x.connection 0) (x.connection 1), x.connection 2⟫ + ⟪nonlin x x, x.spinor⟫ :=
  tri_eq x x x

@[simp] theorem cubic_zero : cubic 0 = 0 := by simp [cubic]

end Tri

/-! Recenter identity via expansion and integration by parts. -/

section Density

open TangentialTrace

private theorem b_expand (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t u y = boundaryHessian 0 u y +
      TangentialFiber.sym 0 (TangentialFiber.adjoint ((flatReference t).connection 0) (u y)) := by
  simp [boundaryHessian, Fin.sum_univ_three, nablaTangentialFiber]
  abel

private theorem nonlin_expand (t : TorusAngles) (x : TangentialFiber) :
    nonlin (flatReference t + x) (flatReference t + x) = nonlin x x +
      (TangentialFiber.sym 0 (TangentialFiber.adjoint ((flatReference t).connection 0) x)).spinor := by
  rw [nonlin_matter, nonlin_matter]
  simp only [TangentialFiber.v_add, v_center, zero_add, TangentialFiber.a_add, Pi.add_apply,
    map_add, _root_.add_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [Fin.sum_univ_three]

private theorem cubic_shift (t : TorusAngles) (x : TangentialFiber) :
    cubic (flatReference t + x) = cubic x + ⟪TangentialFiber.sym 0 (TangentialFiber.adjoint ((flatReference t).connection 0) x), x⟫ := by
  rw [cubic_eq, cubic_eq, nonlin_expand, TangentialFiber.inner_eq]
  have ha1 : (flatReference t).connection 1 = 0 := by simp
  have ha2 : (flatReference t).connection 2 = 0 := by simp
  simp [-a_center, ha1, ha2, inner_add_left, TangentialFiber.a_sym, Fin.sum_univ_three]
  rw [GaugeAlgebra.inner_bracket _ (x.connection 2) (x.connection 1), real_inner_comm (x.connection 2)]
  ring

private theorem total_density (u : TangentialTrace) (y : Tor3) :
    (∑ i, chargeD u i y) / 2 + ⟪dirac u y, (u y).spinor⟫ =
      ⟪boundaryHessian 0 u y, u y⟫ + cubic (u y) := by
  simp only [chargeD, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [GaugeAlgebra.inner_nodes, dirac_eq, inner_add_left, TangentialFiber.inner_eq, cubic_eq]
  ring

private theorem int_of_continuous {f : Tor3 → ℝ} (hc : Continuous f) : Integrable f :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem cubic_int (u : TangentialTrace) : Integrable (fun y => cubic (u y)) := by
  apply int_of_continuous
  have := u.continuous
  unfold cubic
  fun_prop

private theorem charge_int (u : TangentialTrace) (i) : Integrable (chargeD u i) := by
  apply int_of_continuous
  unfold chargeD
  simp_rw [← TangentialFiber.connectionComponent_apply]
  have := u.continuous
  have h := continuous_boundaryHessian u.smooth 0
  fun_prop

private theorem spin_int (u : TangentialTrace) : Integrable (fun y => ⟪dirac u y, (u y).spinor⟫) := by
  apply int_of_continuous
  simp_rw [dirac_eq, ← TangentialFiber.vL_apply]
  have := u.continuous
  have h := continuous_boundaryHessian u.smooth 0
  fun_prop

private theorem energy_int (t : TorusAngles) (u v : TangentialTrace) :
    Integrable (fun y => ⟪boundaryHessian t u y, v y⟫) :=
  int_of_continuous ((continuous_boundaryHessian u.smooth t).inner v.continuous)

theorem energy_symm (t : TorusAngles) (u v : TangentialTrace) : energyB t u v = energyB t v u := by
  rw [energyB, integral_inner_boundaryHessian u.smooth v.smooth, energyB]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_comm ..)

theorem energy_add (t : TorusAngles) (u v w : TangentialTrace) :
    energyB t u (v + w) = energyB t u v + energyB t u w := by
  simp only [energyB, TangentialTrace.add_apply, inner_add_right]
  exact integral_add (energy_int ..) (energy_int ..)

theorem energy_smul (t : TorusAngles) (u : TangentialTrace) (a : ℝ) (v : TangentialTrace) :
    energyB t u (a • v) = a * energyB t u v := by
  simp only [energyB, TangentialTrace.smul_apply, real_inner_smul_right, integral_const_mul]

/-- Total flux in centered coordinates. -/
theorem recenter (t : TorusAngles) (w : TangentialTrace) :
    total (referenceTrace t + w) = energyB t w w + ∫ y, cubic (w y) := by
  have hz : energyB 0 w (referenceTrace t) = 0 := by
    rw [energy_symm]
    simp [energyB, boundaryHessian_zero_referenceTrace]
  unfold total charge spin
  rw [← integral_finsetSum _ (fun i _ => charge_int (referenceTrace t + w) i), ← integral_div]
  have hq : Integrable (fun y => (∑ i, chargeD (referenceTrace t + w) i y) / 2) :=
    (integrable_finsetSum _ (fun _ _ => charge_int ..)).div_const _
  rw [← integral_add hq (spin_int _)]
  refine Eq.trans ?_ (show energyB t w w + (∫ y, cubic (w y)) + energyB 0 w (referenceTrace t) =
    _ by rw [hz, add_zero])
  have hi : Integrable (fun y => ⟪boundaryHessian t w y, w y⟫ + cubic (w y)) :=
    (energy_int t w w).add (cubic_int w)
  unfold energyB
  rw [← integral_add (energy_int ..) (cubic_int _),
    ← integral_add hi (energy_int ..)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  dsimp only
  rw [total_density, TangentialTrace.b_add, TangentialTrace.add_apply, referenceTrace_apply, cubic_shift, b_expand t,
    boundaryHessian_zero_referenceTrace, zero_add, inner_add_right, inner_add_left]
  ring

end Density

/-! Parallel behavior via gauge equivariance. -/

section Parallel

private theorem nonlin_act (g : GaugeGroup) (x y : TangentialFiber) :
    nonlin (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) = Spinor.gauge g (nonlin x y) := by
  have intertwine (a : GaugeAlgebra) (v : Spinor) :
      Spinor.act (Lie.Ad GaugeGroup g a) (Spinor.gauge g v) = Spinor.gauge g (Spinor.act a v) :=
    (Spinor.gauge_act g a v).symm
  simp only [nonlin_matter, TangentialFiber.a_uniformAct, TangentialFiber.v_uniformAct, intertwine,
    map_sum, Spinor.cliff_apply, Spinor.gauge_scalar]

private theorem tri_act (g : GaugeGroup) (x y z : TangentialFiber) :
    tri (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) (TangentialFiber.uniformAct g z) = tri x y z := by
  simp only [tri_eq, TangentialFiber.a_uniformAct, TangentialFiber.v_uniformAct, nonlin_act,
    ← GaugeGroup.lie_ad, Spinor.real_inner_gauge]
  rw [← Lie.Ad_ad GaugeGroup g (x.connection 0) (y.connection 1)]
  exact congrArg (fun a => 2 * a + _) (GaugeGroup.inner_ad g _ _)

private theorem grad_act (g : GaugeGroup) (x : TangentialFiber) :
    grad tri (TangentialFiber.uniformAct g x) = TangentialFiber.uniformAct g (grad tri x) :=
  grad_equivariant _ (TangentialFiber.uniformAct g).surjective (TangentialFiber.inner_uniformAct g) (tri_act g) x

variable {r : TorusAngles} {s : TangentialTrace}

theorem norm_eq_of_parallel (hs : Parallel r s) (y) : ‖s y‖ = ‖s 0‖ := by
  obtain ⟨g, hg⟩ := TangentialTrace.parallel_transport_exists r y
  rw [hg s hs, TangentialFiber.norm_uniformAct]

theorem cubic_eq_of_parallel (hs : Parallel r s) (y) : cubic (s y) = cubic (s 0) := by
  obtain ⟨g, hg⟩ := TangentialTrace.parallel_transport_exists r y
  rw [hg s hs]
  exact tri_act ..

theorem grad_parallel (hs : Parallel r s) :
    ∃ z : TangentialTrace, Parallel r z ∧ ∀ y, grad tri (s y) = z y := by
  have hf : TangentialFiber.uniformAct (DiagonalTorus.gauge r.diag) (grad tri (s 0)) = grad tri (s 0) := by
    rw [← grad_act, TangentialTrace.parallel_holonomy hs]
  obtain ⟨z, hz, hz0⟩ := TangentialTrace.parallel_exists hf
  refine ⟨z, hz, ?_⟩
  intro y
  obtain ⟨g, hg⟩ := TangentialTrace.parallel_transport_exists r y
  rw [hg z hz, hz0, hg s hs, grad_act]

end Parallel

end Yamabe.TorusCap.Flux.SpectralBounds

end

end

end OAI
