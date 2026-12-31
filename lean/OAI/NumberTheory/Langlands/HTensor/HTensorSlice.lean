module

public import OAI.NumberTheory.Langlands.HTensor.HTensorIsometry

/-! # Amplification on one leg and slicing -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.HTensor

open scoped ComplexConjugate

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

section

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable (E) (f : F →L[𝕜] X →L[𝕜] G)

/-- Amplify one input of a bilinear map. -/
def amp : E ⊗₂[𝕜] F →L[𝕜] X →L[𝕜] E ⊗₂[𝕜] G :=
  ((mapL (ContinuousLinearMap.id 𝕜 E)).comp f.flip).flip

@[simp] lemma amp_tmul (x : E) (y : F) (z : X) :
    amp E f (x ⊗₂ₜ[𝕜] y) z = x ⊗₂ₜ[𝕜] f y z := by simp [amp]

lemma norm_amp_le : ‖amp E f‖ ≤ ‖f‖ := by
  rw [amp, ContinuousLinearMap.opNorm_flip]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro z
  grw [ContinuousLinearMap.comp_apply, mapL_apply, norm_map_le,
    ContinuousLinearMap.norm_id_le, one_mul, ContinuousLinearMap.le_opNorm,
    ContinuousLinearMap.opNorm_flip]

end

section

variable [CompleteSpace F]

/-- Slice on the left. -/
def sliceLeft : (E →L[𝕜] 𝕜) →L[𝕜] E ⊗₂[𝕜] F →L[𝕜] F :=
  (ContinuousLinearMap.compL 𝕜 _ _ _
    (lid 𝕜 F).toLinearIsometry.toContinuousLinearMap).comp
    (mapL.flip (ContinuousLinearMap.id 𝕜 F))

@[simp] lemma sliceLeft_tmul (f : E →L[𝕜] 𝕜) (x : E) (y : F) :
    sliceLeft f (x ⊗₂ₜ[𝕜] y) = f x • y := by simp [sliceLeft]

end

variable [CompleteSpace E]

/-- Slice on the right. -/
def slice : (F →L[𝕜] 𝕜) →L[𝕜] E ⊗₂[𝕜] F →L[𝕜] E :=
  (ContinuousLinearMap.compL 𝕜 _ _ _
    (rid 𝕜 E).toLinearIsometry.toContinuousLinearMap).comp
    (mapL (ContinuousLinearMap.id 𝕜 E))

@[simp] lemma slice_tmul (f : F →L[𝕜] 𝕜) (x : E) (y : F) :
    slice f (x ⊗₂ₜ[𝕜] y) = f y • x := by simp [slice]

end OAI.NumberTheory.Langlands.HTensor
