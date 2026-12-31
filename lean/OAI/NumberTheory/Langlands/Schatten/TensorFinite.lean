module

public import OAI.NumberTheory.Langlands.SchattenFinite
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Multiplicativity under finite-dimensional tensor products -/

@[expose] public section

noncomputable section

open TensorProduct

namespace OAI.NumberTheory.Langlands.Schatten

open Langlands

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  (S : E →L[𝕜] F) (T : G →L[𝕜] H)

theorem traceNorm_mapL :
    traceNorm (mapL S T) = traceNorm S * traceNorm T := by
  have := FiniteDimensional.complete 𝕜 E
  have := FiniteDimensional.complete 𝕜 G
  have := FiniteDimensional.complete 𝕜 (E ⊗[𝕜] G)
  let e := S.toLinearMap.singularBasis rfl
  let g := T.toLinearMap.singularBasis rfl
  have he : Singular S e.toHilbertBasis := singular_singularBasis _ _
  have hg : Singular T g.toHilbertBasis := singular_singularBasis _ _
  have h : Singular (mapL S T) (e.tensorProduct g).toHilbertBasis := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    rw [OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.tensorProduct_apply,
      OrthonormalBasis.tensorProduct_apply, mapL_tmul, mapL_tmul, inner_tmul]
    by_cases hi : i = i'
    · have hj := hg (show j ≠ j' from fun hj => hij (Prod.ext hi hj))
      rw [OrthonormalBasis.coe_toHilbertBasis] at hj
      rw [hj, mul_zero]
    · have hi' := he hi
      rw [OrthonormalBasis.coe_toHilbertBasis] at hi'
      rw [hi', zero_mul]
  rw [h.traceNorm_eq, he.traceNorm_eq, hg.traceNorm_eq]
  simp_rw [tsum_fintype, OrthonormalBasis.coe_toHilbertBasis, Fintype.sum_prod_type,
    OrthonormalBasis.tensorProduct_apply, mapL_tmul, norm_tmul, ← Finset.mul_sum,
    ← Finset.sum_mul]

theorem hsNorm_mapL :
    hsNorm (mapL S T) = hsNorm S * hsNorm T := by
  have := FiniteDimensional.complete 𝕜 E
  have := FiniteDimensional.complete 𝕜 F
  have := FiniteDimensional.complete 𝕜 G
  have := FiniteDimensional.complete 𝕜 H
  have := FiniteDimensional.complete 𝕜 (E ⊗[𝕜] G)
  have := FiniteDimensional.complete 𝕜 (F ⊗[𝕜] H)
  let e := stdOrthonormalBasis 𝕜 E
  let g := stdOrthonormalBasis 𝕜 G
  apply (sq_eq_sq₀ (hsNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))).mp
  rw [mul_pow, hsNorm_sq _ (e.tensorProduct g).toHilbertBasis,
    hsNorm_sq S e.toHilbertBasis, hsNorm_sq T g.toHilbertBasis]
  simp_rw [tsum_fintype, OrthonormalBasis.coe_toHilbertBasis, Fintype.sum_prod_type,
    OrthonormalBasis.tensorProduct_apply, mapL_tmul, norm_tmul, mul_pow, ← Finset.mul_sum,
    ← Finset.sum_mul]

end OAI.NumberTheory.Langlands.Schatten
