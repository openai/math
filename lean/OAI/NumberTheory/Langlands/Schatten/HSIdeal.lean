module

public import OAI.NumberTheory.Langlands.Schatten.HSBasis
public import OAI.NumberTheory.Langlands.StrongerNorm.StrongerNormLift

/-! # The Hilbert–Schmidt ideal -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  {S : F →L[𝕜] G} {T : E →L[𝕜] F}

open ContinuousLinearMap

theorem eHsNorm_comp_left_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    eHsNorm (S ∘L T) ≤ ‖S‖ₑ * eHsNorm T := by
  rw [← ennreal_sq_le_sq, mul_pow, eHsNorm_sq _ (basis 𝕜 E),
    eHsNorm_sq _ (basis 𝕜 E), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_pow]
  exact ENNReal.pow_le_pow_left (S.le_opENorm _)

theorem eHsNorm_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    eHsNorm (S ∘L T) ≤ eHsNorm S * ‖T‖ₑ := by
  rw [← eHsNorm_adjoint, adjoint_comp, mul_comm]
  simpa using eHsNorm_comp_left_le T.adjoint S.adjoint

theorem IsHS.comp_left (h : IsHS T) (S : F →L[𝕜] G) : IsHS (S ∘L T) :=
  (eHsNorm_comp_left_le _ _).trans_lt (ENNReal.mul_lt_top enorm_lt_top h)

theorem IsHS.comp (h : IsHS S) (T : E →L[𝕜] F) : IsHS (S ∘L T) :=
  (eHsNorm_comp_le _ _).trans_lt (ENNReal.mul_lt_top h enorm_lt_top)

theorem IsHS.hsNorm_comp_left_le (h : IsHS T) (S : F →L[𝕜] G) :
    hsNorm (S ∘L T) ≤ ‖S‖ * hsNorm T := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top h.eHsNorm_lt_top).ne
    (eHsNorm_comp_left_le S T)
  simpa [hsNorm, ENNReal.toReal_mul] using hh

theorem IsHS.hsNorm_comp_le (h : IsHS S) (T : E →L[𝕜] F) :
    hsNorm (S ∘L T) ≤ hsNorm S * ‖T‖ := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top h.eHsNorm_lt_top enorm_lt_top).ne
    (eHsNorm_comp_le S T)
  simpa [hsNorm, ENNReal.toReal_mul] using hh

namespace HS

/-- Adjoint on the ideal. -/
def adjoint : HS 𝕜 E F ≃ₗᵢ⋆[𝕜] HS 𝕜 F E where
  toFun T := ⟨T.val.adjoint, T.isHS.adjoint⟩
  invFun T := ⟨T.val.adjoint, T.isHS.adjoint⟩
  left_inv T := StrongerNorm.Space.ext T.val.adjoint_adjoint
  right_inv T := StrongerNorm.Space.ext T.val.adjoint_adjoint
  map_add' S T := StrongerNorm.Space.ext (map_add ContinuousLinearMap.adjoint S.val T.val)
  map_smul' c T := StrongerNorm.Space.ext (map_smulₛₗ ContinuousLinearMap.adjoint c T.val)
  norm_map' T := hsNorm_adjoint T.val

@[simp] theorem val_adjoint (T : HS 𝕜 E F) : (adjoint T).val = T.val.adjoint := rfl

@[simp] theorem adjoint_adjoint (T : HS 𝕜 E F) : adjoint (adjoint T) = T :=
  adjoint.symm_apply_apply T

variable (𝕜 E F G)

/-- Composition with a bounded operator on the left. -/
def postcomp : (F →L[𝕜] G) →L[𝕜] HS 𝕜 E F →L[𝕜] HS 𝕜 E G :=
  (hsStronger 𝕜 E G).lift₂ ((compL 𝕜 E F G).bilinearComp (.id _ _) (valL 𝕜 E F))
    fun S T => (eHsNorm_comp_left_le S T.val).trans_eq (by rw [eHsNorm_val])

/-- Composition with a bounded operator on the right. -/
def precomp : (E →L[𝕜] F) →L[𝕜] HS 𝕜 F G →L[𝕜] HS 𝕜 E G :=
  (hsStronger 𝕜 E G).lift₂ ((compL 𝕜 E F G).comp (valL 𝕜 F G)).flip
    fun T S => (eHsNorm_comp_le S.val T).trans_eq (by rw [eHsNorm_val, mul_comm])

theorem norm_postcomp_le : ‖postcomp 𝕜 E F G‖ ≤ 1 :=
  StrongerNorm.norm_lift₂_le _ _ _

theorem norm_precomp_le : ‖precomp 𝕜 E F G‖ ≤ 1 :=
  StrongerNorm.norm_lift₂_le _ _ _

variable {𝕜 E F G}

@[simp] theorem val_postcomp (S : F →L[𝕜] G) (T : HS 𝕜 E F) :
    (postcomp 𝕜 E F G S T).val = S ∘L T.val := rfl

@[simp] theorem val_precomp (S : HS 𝕜 F G) (T : E →L[𝕜] F) :
    (precomp 𝕜 E F G T S).val = S.val ∘L T := rfl

end HS
end OAI.NumberTheory.Langlands.Schatten
