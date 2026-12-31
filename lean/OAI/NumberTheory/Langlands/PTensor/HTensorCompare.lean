module

public import OAI.NumberTheory.Langlands.PTensor.Map
public import OAI.NumberTheory.Langlands.HTensor
import OAI.NumberTheory.Langlands.PTensor.Separation
import OAI.NumberTheory.Langlands.HTensor.HTensorSlice

/-! # Comparison of projective and Hilbert tensors -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.PTensor

open scoped HTensor

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

section

variable {G : Type*}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [T0Space E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] [T0Space G]
  [CompleteSpace F]

variable (F) in
lemma injective_map_left {f : E →L[𝕜] G} (hf : Function.Injective f) :
    Function.Injective (map f (ContinuousLinearMap.id 𝕜 F)) := by
  intro s t h
  apply slice_ext
  intro y
  apply hf
  have H : f.comp (slice (innerSL 𝕜 y)) =
      (slice (innerSL 𝕜 y)).comp (map f (ContinuousLinearMap.id 𝕜 F)) := by ext; simp
  change (f.comp (slice (innerSL 𝕜 y))) s = (f.comp (slice (innerSL 𝕜 y))) t
  simp [H, h]

variable (F) in
lemma injective_map_right {f : E →L[𝕜] G} (hf : Function.Injective f) :
    Function.Injective (map (ContinuousLinearMap.id 𝕜 F) f) := by
  intro s t h
  apply (comm 𝕜 F E).injective
  apply injective_map_left F hf
  rw [← comm_map, ← comm_map, h]

end

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Canonical contraction to Hilbert tensor product. -/
def toHilbert : E ⊗π[𝕜] F →L[𝕜] E ⊗₂[𝕜] F := lift (HTensor.tmul 𝕜)

@[simp] lemma toHilbert_tmul (x : E) (y : F) :
    toHilbert (x ⊗πₜ[𝕜] y) = x ⊗₂ₜ[𝕜] y := by simp [toHilbert]

variable (𝕜 E F)

lemma norm_toHilbert_le : ‖toHilbert (𝕜 := 𝕜) (E := E) (F := F)‖ ≤ 1 :=
  opNorm_le _ zero_le_one (by simp)

lemma toHilbert_injective [CompleteSpace E] [CompleteSpace F] :
    Function.Injective (toHilbert (𝕜 := 𝕜) (E := E) (F := F)) := by
  intro s t h
  apply slice_ext
  intro y
  have H : slice (innerSL 𝕜 y) =
      (HTensor.slice (innerSL 𝕜 y)).comp (toHilbert (E := E)) := by ext; simp
  simp [H, h]

end OAI.NumberTheory.Langlands.PTensor
