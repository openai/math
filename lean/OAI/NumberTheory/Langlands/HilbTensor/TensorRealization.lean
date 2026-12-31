module

public import OAI.NumberTheory.Langlands.HilbRepTensor
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Realizing tensor-product Gram kernels

Iterate algebraic binary tensor product and completion. Along with the realization,
build tensor products of bounded operators. This is where the norm bound is obtained.

For now we require neither multilinearity (automatic) nor density (take closed span later).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbTensor

open scoped InnerProductSpace TensorProduct
open UniformSpace

private lemma norm_completion_le {E F : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) :
    ‖T.completion‖ ≤ ‖T‖ := by
  refine T.completion.opNorm_le_bound (norm_nonneg _) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le T.completion.continuous.norm (continuous_const.mul continuous_norm)
  | ih x => simpa using T.le_opNorm x

variable {ι : Type} {E F : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

lemma exists_realization (T : ∀ i, E i →L[ℂ] F i) (s : Finset ι) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : CompleteSpace V) (a : (∀ i, E i) → V)
      (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (b : (∀ i, F i) → W)
      (R : V →L[ℂ] W),
      (∀ x y, ⟪a x, a y⟫_ℂ = ∏ i ∈ s, ⟪x i, y i⟫_ℂ) ∧
      (∀ x y, ⟪b x, b y⟫_ℂ = ∏ i ∈ s, ⟪x i, y i⟫_ℂ) ∧
      (∀ x, R (a x) = b (fun i => T i (x i))) ∧
      ‖R‖ ≤ ∏ i ∈ s, ‖T i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ => 1,
      ℂ, inferInstance, inferInstance, inferInstance, fun _ => 1,
      1, by simp, by simp, fun _ => rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V, _, _, _, a, W, _, _, _, b, R, ha, hb, hr, hn⟩ := ih
    refine ⟨Completion (E i ⊗[ℂ] V), inferInstance, inferInstance, inferInstance,
      fun x => ↑(x i ⊗ₜ[ℂ] a x), Completion (F i ⊗[ℂ] W),
      inferInstance, inferInstance, inferInstance, fun x => ↑(x i ⊗ₜ[ℂ] b x),
      (TensorProduct.mapL (T i) R).completion, ?_, ?_, ?_, ?_⟩
    · intro x y; simp [hi, ha]
    · intro x y; simp [hi, hb]
    · intro x; simp [hr]
    · rw [Finset.prod_insert hi]
      exact (norm_completion_le _).trans ((TensorProduct.norm_mapL_le (T i) R).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))

end OAI.NumberTheory.Langlands.HilbTensor
