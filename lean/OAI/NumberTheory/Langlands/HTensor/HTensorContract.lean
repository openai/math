module

public import OAI.NumberTheory.Langlands.HTensor.HTensorSlice
import OAI.NumberTheory.Langlands.HTensor.HTensorPair
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Amplified contraction

Given bounded bilinear maps `f : E × G → 𝕜` and `g : F × H → X` for Hilbert spaces
`E,F,G,H` and Banach space `X`, there is a canonical bounded bilinear map
`contract f g : (E ⊗₂ F) × (G ⊗₂ H) → X`.
We reduce its norm estimate to scalar pairings via Hahn–Banach.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.HTensor

open scoped TensorProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace H] [T0Space X]

variable (f : E →L[𝕜] G →L[𝕜] 𝕜) (g : F →L[𝕜] H →L[𝕜] X)

private def alg : E ⊗[𝕜] F →ₗ[𝕜] G ⊗₂[𝕜] H →L[𝕜] X :=
  TensorProduct.lift (LinearMap.mk₂ 𝕜
    (fun x y => (g y).comp (sliceLeft (f x)))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp))

private lemma alg_tmul (x : E) (y : F) :
    alg f g (x ⊗ₜ[𝕜] y) = (g y).comp (sliceLeft (f x)) := by
  rw [alg, TensorProduct.lift.tmul]; rfl

variable [CompleteSpace G]

open ContinuousLinearMap

private lemma alg_eval (p : X →L[𝕜] 𝕜) (s : E ⊗[𝕜] F) (t : G ⊗₂[𝕜] H) :
    p (alg f g s t) = pair f ((compL 𝕜 H X 𝕜 p).comp g) (ofTensor s) t := by
  induction s with
  | tmul x y =>
    induction t with
    | closed => exact isClosed_eq (p.continuous.comp (alg _ _ _).continuous) (pair _ _ _).continuous
    | tmul z w => simp [alg_tmul]
    | add _ _ hs ht => rw [map_add, map_add, hs, ht, map_add]
  | add _ _ hs ht => simp [hs, ht]

private lemma alg_bound (s : E ⊗[𝕜] F) :
    ‖alg f g s‖ ≤ (‖f‖ * ‖g‖) * ‖s‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro t
  obtain ⟨p, hp, he⟩ := exists_dual_vector'' 𝕜 (alg f g s t)
  have he' : ‖alg f g s t‖ = ‖p (alg f g s t)‖ := by simp [he]
  rw [he', alg_eval]
  grw [le_opNorm₂, LinearIsometry.norm_map, norm_pair_le, opNorm_comp_le,
    le_opNorm, norm_compL_le, hp]
  simp

variable [CompleteSpace X]

/-- Amplified contraction. -/
def contract : E ⊗₂[𝕜] F →L[𝕜] G ⊗₂[𝕜] H →L[𝕜] X :=
  HTensor.extend ((alg f g).mkContinuous _ (alg_bound f g))

lemma norm_contract_le : ‖contract f g‖ ≤ ‖f‖ * ‖g‖ :=
  (norm_extend_le _).trans (LinearMap.mkContinuous_norm_le _ (by positivity) _)

lemma contract_tmul (x : E) (y : F) :
    contract f g (x ⊗₂ₜ[𝕜] y) = (g y).comp (sliceLeft (f x)) := by
  rw [contract, extend_tmul]; exact alg_tmul f g x y

@[simp] lemma contract_tmul_tmul (x : E) (y : F) (z : G) (w : H) :
    contract f g (x ⊗₂ₜ[𝕜] y) (z ⊗₂ₜ[𝕜] w) = f x z • g y w := by simp [contract_tmul]

end OAI.NumberTheory.Langlands.HTensor
