module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneLabels


public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Stars

open ThetaGates UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane

lemma rotate (γ : SL(2,ℝ)) (τ : ℍ) (v : Plane ℝ) :
    Z (γ • τ) (motion γ *ᵥ v) = Z τ v / denom γ τ := by
  have h : (↑(γ • τ) : ℂ) = num γ τ / denom γ τ :=
    coe_specialLinearGroup_apply ..
  rw [Z, h]
  have := denom_ne_zero γ τ
  field_simp
  rw [show Z τ v = ↑(γ.val.det) * Z τ v by simp, det_fin_two]
  simp [num, denom, Z, mulVec, dotProduct,
    motion_apply, reverseSign_apply, show finTwoEquiv.symm false = 0 from rfl,
    show finTwoEquiv.symm true = 1 from rfl]
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Stars
