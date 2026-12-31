module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Algebraic Hilbert-space tensors with finite second leg
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorProduct
open _root_.TensorProduct

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable (𝕜 E F) in
/-- Tensoring in the algebraic tensor product. -/
def mkHilb : E →L[𝕜] F →L[𝕜] E ⊗[𝕜] F :=
  (mk 𝕜 E F).mkContinuous₂ 1 (by simp)

@[simp] lemma mkHilb_apply (x : E) (y : F) :
    mkHilb 𝕜 E F x y = x ⊗ₜ[𝕜] y := rfl

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 F)

open WithLp

variable (E)

/-- Synthesize tensors via second-leg coordinates. -/
def ofColumns : PiLp 2 (fun _ : ι => E) →ₗᵢ[𝕜] E ⊗[𝕜] F :=
  LinearMap.isometryOfInner {
    toFun := fun v => ∑ i, v i ⊗ₜ[𝕜] b i
    map_add' := by simp [add_tmul, Finset.sum_add_distrib]
    map_smul' := by simp [smul_tmul', Finset.smul_sum]
  } (by
    classical
    intro x y
    change ⟪∑ i, _, ∑ i, _⟫_𝕜 = _
    simp [PiLp.inner_apply, sum_inner, inner_sum, orthonormal_iff_ite.mp b.orthonormal, mul_ite])

variable {E}

lemma ofColumns_apply (v) : ofColumns E b v = ∑ i, v i ⊗ₜ[𝕜] b i := rfl

lemma ofColumns_tmul (x : E) (y : F) :
    ofColumns E b (toLp 2 fun i => ⟪b i, y⟫_𝕜 • x) = x ⊗ₜ[𝕜] y := by
  rw [ofColumns_apply]
  conv_rhs => rw [← b.sum_repr' y]
  simp [tmul_sum, smul_tmul, tmul_smul]

lemma surjective_ofColumns : Function.Surjective (ofColumns E b) := by
  intro z
  induction z with
  | tmul => exact ⟨_, ofColumns_tmul ..⟩
  | add _ _ hx hy =>
    rcases hx with ⟨x, rfl⟩
    rcases hy with ⟨y, rfl⟩
    exact ⟨_, map_add _ _ _⟩

variable (E) in
/-- Coordinates against the second leg. -/
def columns : E ⊗[𝕜] F ≃ₗᵢ[𝕜] PiLp 2 (fun _ : ι => E) :=
  (LinearIsometryEquiv.ofSurjective _ (surjective_ofColumns b)).symm

lemma columns_symm_apply (v) : (columns E b).symm v = ∑ i, v i ⊗ₜ[𝕜] b i := rfl

lemma sum_columns (z : E ⊗[𝕜] F) : ∑ i, columns E b z i ⊗ₜ[𝕜] b i = z :=
  (columns E b).symm_apply_apply z

@[simp] lemma columns_tmul (x : E) (y : F) (i : ι) :
    columns E b (x ⊗ₜ[𝕜] y) i = ⟪b i, y⟫_𝕜 • x := by
  rw [← ofColumns_tmul b]
  exact congrArg (fun z : PiLp 2 (fun _ : ι => E) => z i)
    ((columns E b).apply_symm_apply (toLp 2 fun j => ⟪b j, y⟫_𝕜 • x))

instance [FiniteDimensional 𝕜 F] [CompleteSpace E] : CompleteSpace (E ⊗[𝕜] F) :=
  (columns E (stdOrthonormalBasis 𝕜 F)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

end OAI.NumberTheory.Langlands.TensorProduct
