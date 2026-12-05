module
public import OAI.Yamabe.TorusCap.BoundaryFieldAction
public import OAI.Yamabe.TorusCap.BoundaryFieldLaws
import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Monopole.SpinorGaugeLie

namespace OAI

/-! Metric and infinitesimal properties of the gauge action on tangential fields. -/

public noncomputable section
namespace Yamabe.TorusCap.TangentialFiber

open Yamabe Monopole Manifolds
open scoped RealInnerProductSpace

private theorem infinitesimal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : GaugeGroup →G (E ≃L[ℝ] E)) :
    HasFDerivAt (fun x => (f (Lie.exp GaugeGroup x)).toContinuousLinearMap)
      (f.dLie : GaugeAlgebra →L[ℝ] E →L[ℝ] E) 0 := by
  let L : GaugeAlgebra →L[ℝ] E →L[ℝ] E := f.dLie
  have h : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ _) (L 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero.hasFDerivAt
  simp_rw [f.map_exp, Lie.exp_gl]
  exact h.comp _ L.hasFDerivAt

theorem dLie_uniformAct :
    (uniformAct.dLie : GaugeAlgebra →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber) = adjoint := by
  have h := infinitesimal uniformAct
  simp_rw [uniformAct_clm] at h
  have hA := infinitesimal (Lie.Ad GaugeGroup)
  have hV := infinitesimal Spinor.gauge
  rw [Lie.dLie_Ad_eq_ad, GaugeGroup.lie_ad] at hA
  rw [Spinor.dLie_gauge] at hV
  have h' := diagL.hasFDerivAt.comp _ (hA.prodMk hV)
  simp only [Function.comp_def, diagL_apply] at h'
  rw [h.unique h']
  apply ContinuousLinearMap.ext
  intro x
  rw [adjoint_diag, ContinuousLinearMap.comp_apply, diagL_apply]
  rfl

@[simp] theorem norm_uniformAct (g w) :
    ‖uniformAct g w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h (a : GaugeAlgebra) : ‖Lie.Ad GaugeGroup g a‖ = ‖a‖ := GaugeGroup.norm_ad g a
  simp [norm_sq_eq, h]

@[simp] theorem inner_uniformAct (g w v) :
    ⟪uniformAct g w, uniformAct g v⟫ = ⟪w, v⟫ :=
  LinearIsometry.inner_map_map
    (⟨(uniformAct g).toLinearMap, norm_uniformAct g⟩ : TangentialFiber →ₗᵢ[ℝ] TangentialFiber) _ _

theorem sym_uniformAct (i g w) :
    sym i (uniformAct g w) = uniformAct g (sym i w) := by
  change sym i ((uniformAct g).toContinuousLinearMap w) =
    (uniformAct g).toContinuousLinearMap (sym i w)
  rw [uniformAct_clm]
  exact (diag_sym _ _ _ (by simp [Spinor.cliff_apply, Spinor.gauge_scalar]) _).symm

end Yamabe.TorusCap.TangentialFiber

end

end OAI
