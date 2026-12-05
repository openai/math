module
public import OAI.Yamabe.TorusCap.BoundaryFieldLaws
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Sobolev.TorusDerivatives

namespace OAI

/-! Trace regularity and Green identity. -/

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole Sobolev Gauge Manifolds MeasureTheory
open scoped RealInnerProductSpace

namespace TangentialTrace

private theorem ord' :
    (Fintype.card (Fin 3) : ℝ) / 2 < ((gaugeOrder+1 : ℕ) : ℝ) - 1/2 - 1 := by
  norm_num [gaugeOrder, baseOrder_eq]

protected theorem smooth (u : TangentialTrace) : Smooth 1 u := by
  rw [← eval_coeTrace]
  exact (coeTrace u).smooth_eval (k := 1) (by simpa using (lt_sub_iff_add_lt.mp ord'))

theorem exists_of_smooth {f : Tor3 → TangentialFiber} (hf : Smooth ⊤ f) : ∃ u :
    TangentialTrace, ⇑u = f := by
  refine ⟨coeTrace.symm (modeOf _ f), ?_⟩
  rw [← eval_coeTrace, coeTrace.apply_symm_apply]
  exact eval_modeOf_of_smooth ord hf

def sliceDerivativeL (i : Fin 3) : TangentialTrace →L[ℝ] C(Tor3, TangentialFiber) :=
  (ContinuousLinearMap.apply ℝ TangentialFiber (Hexagonal.e i)).compLeftContinuous ℝ Tor3 ∘L
    Modes.toContinuous ord' ∘L Modes.spatial (sub_add_cancel _ _).le ∘L
    coeTrace.toContinuousLinearMap

@[simp] theorem sliceDerivativeL_apply (i u y) :
    sliceDerivativeL i u y = sliceDerivative i u y := by
  unfold sliceDerivative
  rw [← eval_coeTrace, Modes.diff_eval _ (sub_add_cancel _ _).le ord']
  simp [AddMonoidHom.compLeftContinuous, sliceDerivativeL]

def nablaL (t : TorusAngles) (i : Fin 3) : TangentialTrace →L[ℝ] C(Tor3, TangentialFiber) :=
  sliceDerivativeL i +
    (TangentialFiber.adjoint ((flatReference t).connection i)).compLeftContinuous ℝ Tor3 ∘L toContinuous

def bL (t : TorusAngles) : TangentialTrace →L[ℝ] C(Tor3, TangentialFiber) :=
  ∑ i, (TangentialFiber.sym i).compLeftContinuous ℝ Tor3 ∘L nablaL t i

def divL (t : TorusAngles) : TangentialTrace →L[ℝ] C(Tor3, GaugeAlgebra) :=
  ∑ i, (TangentialFiber.connectionComponent i).compLeftContinuous ℝ Tor3 ∘L nablaL t i

@[simp] theorem nablaL_apply (t i u y) :
    nablaL t i u y = nablaTangentialFiber t i u y := by simp [AddMonoidHom.compLeftContinuous, nablaL, nablaTangentialFiber]
@[simp] theorem bL_apply (t u y) :
    bL t u y = boundaryHessian t u y := by simp [AddMonoidHom.compLeftContinuous, bL, boundaryHessian]
@[simp] theorem divL_apply (t u y) :
    divL t u y = boundaryDiv t u y := by simp [AddMonoidHom.compLeftContinuous, divL, boundaryDiv]

@[simp] protected theorem sliceDerivative_zero (i) (y) :
    sliceDerivative i (0 : TangentialTrace) y = 0 := by
  simp_rw [← sliceDerivativeL_apply, map_zero]
  rfl

@[simp] protected theorem sliceDerivative_add (i) (u v : TangentialTrace) (y) :
    sliceDerivative i (u + v : TangentialTrace) y = sliceDerivative i u y + sliceDerivative i v y := by
  simp_rw [← sliceDerivativeL_apply, map_add]
  rfl

@[simp] protected theorem sliceDerivative_sub (i) (u v : TangentialTrace) (y) :
    sliceDerivative i (u - v : TangentialTrace) y = sliceDerivative i u y - sliceDerivative i v y := by
  simp_rw [← sliceDerivativeL_apply, map_sub]
  rfl

@[simp] protected theorem sliceDerivative_neg (i) (u : TangentialTrace) (y) :
    sliceDerivative i (-u : TangentialTrace) y = -sliceDerivative i u y := by
  simp_rw [← sliceDerivativeL_apply, map_neg]
  rfl

@[simp] protected theorem sliceDerivative_smul (i) (c : ℝ) (u : TangentialTrace) (y) :
    sliceDerivative i (c • u : TangentialTrace) y = c • sliceDerivative i u y := by
  simp_rw [← sliceDerivativeL_apply, map_smul]
  rfl

@[simp] theorem nabla_zero (t i) (y) :
    nablaTangentialFiber t i (0 : TangentialTrace) y = 0 := by
  simp_rw [← nablaL_apply, map_zero]
  rfl

@[simp] theorem nabla_add (t i) (u v : TangentialTrace) (y) :
    nablaTangentialFiber t i (u + v : TangentialTrace) y = nablaTangentialFiber t i u y + nablaTangentialFiber t i v y := by
  simp_rw [← nablaL_apply, map_add]
  rfl

@[simp] theorem nabla_sub (t i) (u v : TangentialTrace) (y) :
    nablaTangentialFiber t i (u - v : TangentialTrace) y = nablaTangentialFiber t i u y - nablaTangentialFiber t i v y := by
  simp_rw [← nablaL_apply, map_sub]
  rfl

@[simp] theorem nabla_neg (t i) (u : TangentialTrace) (y) :
    nablaTangentialFiber t i (-u : TangentialTrace) y = -nablaTangentialFiber t i u y := by
  simp_rw [← nablaL_apply, map_neg]
  rfl

@[simp] theorem nabla_smul (t i) (c : ℝ) (u : TangentialTrace) (y) :
    nablaTangentialFiber t i (c • u : TangentialTrace) y = c • nablaTangentialFiber t i u y := by
  simp_rw [← nablaL_apply, map_smul]
  rfl

@[simp] theorem b_zero (t) (y) :
    boundaryHessian t (0 : TangentialTrace) y = 0 := by
  simp_rw [← bL_apply, map_zero]
  rfl

@[simp] theorem b_add (t) (u v : TangentialTrace) (y) :
    boundaryHessian t (u + v : TangentialTrace) y = boundaryHessian t u y + boundaryHessian t v y := by
  simp_rw [← bL_apply, map_add]
  rfl

@[simp] theorem b_sub (t) (u v : TangentialTrace) (y) :
    boundaryHessian t (u - v : TangentialTrace) y = boundaryHessian t u y - boundaryHessian t v y := by
  simp_rw [← bL_apply, map_sub]
  rfl

@[simp] theorem b_neg (t) (u : TangentialTrace) (y) :
    boundaryHessian t (-u : TangentialTrace) y = -boundaryHessian t u y := by
  simp_rw [← bL_apply, map_neg]
  rfl

@[simp] theorem b_smul (t) (c : ℝ) (u : TangentialTrace) (y) :
    boundaryHessian t (c • u : TangentialTrace) y = c • boundaryHessian t u y := by
  simp_rw [← bL_apply, map_smul]
  rfl

@[simp] protected theorem div_zero (t) (y) :
    boundaryDiv t (0 : TangentialTrace) y = 0 := by
  simp_rw [← divL_apply, map_zero]
  rfl

@[simp] protected theorem div_add (t) (u v : TangentialTrace) (y) :
    boundaryDiv t (u + v : TangentialTrace) y = boundaryDiv t u y + boundaryDiv t v y := by
  simp_rw [← divL_apply, map_add]
  rfl

@[simp] protected theorem div_sub (t) (u v : TangentialTrace) (y) :
    boundaryDiv t (u - v : TangentialTrace) y = boundaryDiv t u y - boundaryDiv t v y := by
  simp_rw [← divL_apply, map_sub]
  rfl

@[simp] protected theorem div_neg (t) (u : TangentialTrace) (y) :
    boundaryDiv t (-u : TangentialTrace) y = -boundaryDiv t u y := by
  simp_rw [← divL_apply, map_neg]
  rfl

@[simp] protected theorem div_smul (t) (c : ℝ) (u : TangentialTrace) (y) :
    boundaryDiv t (c • u : TangentialTrace) y = c • boundaryDiv t u y := by
  simp_rw [← divL_apply, map_smul]
  rfl

end TangentialTrace

variable {u v : Tor3 → TangentialFiber}

theorem continuous_nablaTangentialFiber (hu : Smooth 1 u) (t i) :
    Continuous (nablaTangentialFiber t i u) :=
  (continuous_sliceDerivative hu i).add ((TangentialFiber.adjoint _).continuous.comp hu.continuous)

theorem continuous_boundaryHessian (hu : Smooth 1 u) (t) :
    Continuous (boundaryHessian t u) :=
  continuous_finsetSum _ (fun i _ => (TangentialFiber.sym i).continuous.comp (continuous_nablaTangentialFiber hu t i))

theorem continuous_boundaryDiv (hu : Smooth 1 u) (t) :
    Continuous (boundaryDiv t u) := by
  unfold boundaryDiv
  simp_rw [← TangentialFiber.connectionComponent_apply]
  exact continuous_finsetSum _ (fun i _ => (TangentialFiber.connectionComponent i).continuous.comp (continuous_nablaTangentialFiber hu t i))

theorem integral_inner_nablaTangentialFiber (hu : Smooth 1 u) (hv : Smooth 1 v) (t i) :
    (∫ y, ⟪nablaTangentialFiber t i u y, v y⟫) = -∫ y, ⟪u y, nablaTangentialFiber t i v y⟫ := by
  simp only [nablaTangentialFiber, inner_add_left, inner_add_right, TangentialFiber.inner_adjoint]
  have h {f g : Tor3 → TangentialFiber} (hf : Continuous f) (hg : Continuous g) :
      Integrable (fun y => ⟪f y, g y⟫) :=
    (hf.inner hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : Continuous (fun y => TangentialFiber.adjoint ((flatReference t).connection i) (v y)) :=
    (TangentialFiber.adjoint _).continuous.comp hv.continuous
  have hb : Integrable (fun y => -⟪u y, TangentialFiber.adjoint ((flatReference t).connection i) (v y)⟫) :=
    (h hu.continuous ha).neg
  rw [integral_add (h (continuous_sliceDerivative hu i) hv.continuous) hb,
    integral_add (h hu.continuous (continuous_sliceDerivative hv i)) (h hu.continuous ha),
    integral_inner_sliceDerivative hu hv, integral_neg, neg_add, neg_neg]

theorem integral_inner_boundaryHessian (hu : Smooth 1 u) (hv : Smooth 1 v) (t) :
    (∫ y, ⟪boundaryHessian t u y, v y⟫) = ∫ y, ⟪u y, boundaryHessian t v y⟫ := by
  simp only [boundaryHessian, sum_inner, inner_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [TangentialFiber.inner_sym, integral_neg]
    rw [integral_inner_nablaTangentialFiber hu (v := fun y => TangentialFiber.sym i (v y))
      ((smooth_iff.mpr (TangentialFiber.sym i).contDiff).comp hv), neg_neg]
    simp [nablaTangentialFiber, sliceDerivative_clm hv, TangentialFiber.sym_adjoint]
  · exact fun i _ => (hu.continuous.inner ((TangentialFiber.sym i).continuous.comp
      (continuous_nablaTangentialFiber hv t i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact fun i _ => (((TangentialFiber.sym i).continuous.comp
      (continuous_nablaTangentialFiber hu t i)).inner hv.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem parallel_referenceTrace (t r) : Parallel t (referenceTrace r) := by
  intro i y
  rw [show ⇑(referenceTrace r) = (fun _ => flatReference r) from funext (referenceTrace_apply _)]
  rw [nablaTangentialFiber, sliceDerivative_const, zero_add]
  apply TangentialFiber.ext
  · intro j
    rw [TangentialFiber.a_adjoint, TangentialFiber.bracket_center, TangentialFiber.a_zero, Pi.zero_apply]
  · simp

end Yamabe.TorusCap

end

end OAI
