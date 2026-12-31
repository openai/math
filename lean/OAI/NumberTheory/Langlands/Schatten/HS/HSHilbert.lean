module

public import OAI.NumberTheory.Langlands.Schatten.HSBasis

/-! # Hilbert structure on the space of Hilbert–Schmidt operators -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable {ι : Type*} [CompleteSpace E] [CompleteSpace F]

namespace HS

/-- Read off the columns of an operator. This is even surjective (later). -/
def columns (b : HilbertBasis ι 𝕜 E) :
    HS 𝕜 E F →ₗᵢ[𝕜] lp (fun _ : ι => F) 2 where
  toFun T := ⟨fun i => T.val (b i), memℓp_two_iff.mpr (T.isHS.hasSum b).summable⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' T := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_norm_sq]
    exact (T.isHS.hasSum b).tsum_eq

@[simp] theorem columns_apply (b : HilbertBasis ι 𝕜 E) (T : HS 𝕜 E F) (i : ι) :
    columns b T i = T.val (b i) := rfl

instance : Inner 𝕜 (HS 𝕜 E F) :=
  ⟨fun S T => inner 𝕜 (columns (basis 𝕜 E) S) (columns (basis 𝕜 E) T)⟩

theorem inner_def (S T : HS 𝕜 E F) :
    inner 𝕜 S T = inner 𝕜 (columns (basis 𝕜 E) S) (columns (basis 𝕜 E) T) := rfl

instance : InnerProductSpace 𝕜 (HS 𝕜 E F) where
  norm_sq_eq_re_inner T := by rw [inner_def, inner_self_eq_norm_sq, LinearIsometry.norm_map]
  conj_inner_symm S T := by simp only [inner_def, inner_conj_symm]
  add_left := by intros; simp only [inner_def, map_add, inner_add_left]
  smul_left := by intros; simp only [inner_def, map_smul, inner_smul_left]

theorem hasSum_inner (S T : HS 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i => inner 𝕜 (S.val (b i)) (T.val (b i))) (inner 𝕜 S T) := by
  rw [← (columns b).inner_map_map]
  exact lp.hasSum_inner (columns b S) (columns b T)

theorem inner_eq_tsum (S T : HS 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    inner 𝕜 S T = ∑' i, inner 𝕜 (S.val (b i)) (T.val (b i)) :=
  (S.hasSum_inner T b).tsum_eq.symm

end HS

end OAI.NumberTheory.Langlands.Schatten
