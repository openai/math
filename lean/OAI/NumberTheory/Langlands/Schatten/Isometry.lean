module

public import OAI.NumberTheory.Langlands.Schatten.Trace

/-! # Invariance under isometries -/

@[expose] public section

noncomputable section

open scoped ENNReal
open ContinuousLinearMap

namespace OAI.NumberTheory.Langlands.Schatten

universe u v

variable {𝕜 : Type u} {E : Type v} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {ι : Type*}

variable {G H : Type*}
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace E] [CompleteSpace F] in
theorem enorm_le_one {S : E →L[𝕜] F} (h : ‖S‖ ≤ 1) : ‖S‖ₑ ≤ 1 := by
  simpa using ENNReal.ofReal_le_ofReal h

local postfix:max "°ₗ" => LinearIsometry.toContinuousLinearMap

variable (u : E →ₗᵢ[𝕜] G) (v : F →ₗᵢ[𝕜] H) (T : E →L[𝕜] F)

theorem adjoint_isometry_comp :
    (v°ₗ).adjoint ∘L v°ₗ = ContinuousLinearMap.id _ _ :=
  v.adjoint_comp_self

theorem adjoint_isometry_apply (y : F) :
    (v°ₗ).adjoint (v y) = y :=
  DFunLike.congr_fun (adjoint_isometry_comp v) y

theorem eTraceNorm_comp_left_le_of_bound {S : F →L[𝕜] H} (h : ‖S‖ ≤ 1) :
    eTraceNorm (S ∘L T) ≤ eTraceNorm T :=
  (eTraceNorm_comp_left_le S T).trans ((mul_le_mul_left (enorm_le_one h) _).trans_eq (one_mul _))

theorem eTraceNorm_isometry_comp :
    eTraceNorm (v°ₗ ∘L T) = eTraceNorm T := by
  refine le_antisymm (eTraceNorm_comp_left_le_of_bound T v.norm_toContinuousLinearMap_le) ?_
  have h : ‖(v°ₗ).adjoint‖ ≤ 1 := by simpa using v.norm_toContinuousLinearMap_le
  simpa only [← comp_assoc, adjoint_isometry_comp, id_comp] using
    eTraceNorm_comp_left_le_of_bound (v°ₗ ∘L T) h

theorem eTraceNorm_comp_adjoint_isometry :
    eTraceNorm (T ∘L (u°ₗ).adjoint) = eTraceNorm T := by
  rw [← eTraceNorm_adjoint, adjoint_comp, adjoint_adjoint, eTraceNorm_isometry_comp,
    eTraceNorm_adjoint]

theorem traceNorm_isometry_comp :
    traceNorm (v°ₗ ∘L T) = traceNorm T := by simp [traceNorm, eTraceNorm_isometry_comp]

theorem traceNorm_comp_adjoint_isometry :
    traceNorm (T ∘L (u°ₗ).adjoint) = traceNorm T := by
  simp [traceNorm, eTraceNorm_comp_adjoint_isometry]

namespace TC

/-- Extend by zero along isometries. -/
def extend : TC 𝕜 E F →ₗᵢ[𝕜] TC 𝕜 G H where
  toLinearMap :=
    (postcomp _ _ _ _ v°ₗ ∘L precomp _ _ _ _ (u°ₗ).adjoint).toLinearMap
  norm_map' A := by
    rw [← traceNorm_val, coe_coe, comp_apply, val_postcomp, val_precomp,
      traceNorm_isometry_comp, traceNorm_comp_adjoint_isometry, traceNorm_val]

@[simp] theorem val_extend (A : TC 𝕜 E F) :
    (extend u v A).val = v°ₗ ∘L A.val ∘L (u°ₗ).adjoint := rfl

theorem extend_rankOne (y : F) (x : E) :
    extend u v (rankOne 𝕜 y x) = rankOne 𝕜 (v y) (u x) := by
  apply StrongerNorm.Space.ext
  rw [val_extend, val_rankOne, val_rankOne, InnerProductSpace.rankOne_comp,
    InnerProductSpace.comp_rankOne, ContinuousLinearMap.adjoint_adjoint]
  rfl

end TC

theorem eHsNorm_comp_left_le_of_bound {S : F →L[𝕜] H} (h : ‖S‖ ≤ 1) :
    eHsNorm (S ∘L T) ≤ eHsNorm T :=
  (eHsNorm_comp_left_le S T).trans ((mul_le_mul_left (enorm_le_one h) _).trans_eq (one_mul _))

theorem eHsNorm_isometry_comp :
    eHsNorm (v°ₗ ∘L T) = eHsNorm T := by
  refine le_antisymm (eHsNorm_comp_left_le_of_bound T v.norm_toContinuousLinearMap_le) ?_
  have h : ‖(v°ₗ).adjoint‖ ≤ 1 := by simpa using v.norm_toContinuousLinearMap_le
  simpa only [← comp_assoc, adjoint_isometry_comp, id_comp] using
    eHsNorm_comp_left_le_of_bound (v°ₗ ∘L T) h

theorem eHsNorm_comp_adjoint_isometry :
    eHsNorm (T ∘L (u°ₗ).adjoint) = eHsNorm T := by
  rw [← eHsNorm_adjoint, adjoint_comp, adjoint_adjoint, eHsNorm_isometry_comp,
    eHsNorm_adjoint]

theorem hsNorm_isometry_comp :
    hsNorm (v°ₗ ∘L T) = hsNorm T := by simp [hsNorm, eHsNorm_isometry_comp]

theorem hsNorm_comp_adjoint_isometry :
    hsNorm (T ∘L (u°ₗ).adjoint) = hsNorm T := by
  simp [hsNorm, eHsNorm_comp_adjoint_isometry]

namespace HS

/-- Extend by zero along isometries. -/
def extend : HS 𝕜 E F →ₗᵢ[𝕜] HS 𝕜 G H where
  toLinearMap :=
    (postcomp _ _ _ _ v°ₗ ∘L precomp _ _ _ _ (u°ₗ).adjoint).toLinearMap
  norm_map' A := by
    rw [← hsNorm_val, coe_coe, comp_apply, val_postcomp, val_precomp,
      hsNorm_isometry_comp, hsNorm_comp_adjoint_isometry, hsNorm_val]

@[simp] theorem val_extend (A : HS 𝕜 E F) :
    (extend u v A).val = v°ₗ ∘L A.val ∘L (u°ₗ).adjoint := rfl

theorem extend_rankOne (y : F) (x : E) :
    extend u v (rankOne 𝕜 y x) = rankOne 𝕜 (v y) (u x) := by
  apply StrongerNorm.Space.ext
  rw [val_extend, val_rankOne, val_rankOne, InnerProductSpace.rankOne_comp,
    InnerProductSpace.comp_rankOne, ContinuousLinearMap.adjoint_adjoint]
  rfl

end HS

theorem trace_isometry_conjugate (S : E →L[𝕜] E) :
    trace (u°ₗ ∘L S ∘L (u°ₗ).adjoint) = trace S := by
  by_cases h : IsTraceClass S
  · rw [← (h.comp _).trace_comp_comm, comp_assoc, adjoint_isometry_comp, comp_id]
  · rw [trace, trace, ite_eq_right h, ite_eq_right]
    simpa [IsTraceClass, eTraceNorm_isometry_comp, eTraceNorm_comp_adjoint_isometry] using h

theorem TC.trace_extend (A : TC 𝕜 E E) :
    TC.trace 𝕜 G (TC.extend u u A) = TC.trace 𝕜 E A := by
  rw [← TC.trace_val, TC.val_extend, trace_isometry_conjugate, TC.trace_val]

end OAI.NumberTheory.Langlands.Schatten
