module

public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! # Singular value decomposition -/

@[expose] public section

noncomputable section

open Module

namespace OAI.NumberTheory.Langlands.LinearMap
open _root_.LinearMap
open Langlands

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {n m : ℕ} (T : E →ₗ[𝕜] F)

section
variable (hn : finrank 𝕜 E = n)

/-- Right singular vectors in descending order of singular value. -/
def singularBasis (hn : finrank 𝕜 E = n) : OrthonormalBasis (Fin n) 𝕜 E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn

theorem adjoint_apply_apply_singularBasis (i : Fin n) :
    T.adjoint (T (T.singularBasis hn i)) =
      (T.singularValues i : 𝕜)^2 • T.singularBasis hn i := by
  rw [← RCLike.ofReal_pow, T.sq_singularValues_fin hn]
  exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i

theorem inner_apply_singularBasis (x : E) (i : Fin n) :
    inner 𝕜 (T x) (T (T.singularBasis hn i)) =
      (T.singularValues i : 𝕜)^2 * inner 𝕜 x (T.singularBasis hn i) := by
  rw [← adjoint_inner_right, adjoint_apply_apply_singularBasis, inner_smul_right]

theorem orthogonal_apply_singularBasis {i j : Fin n} (h : i ≠ j) :
    inner 𝕜 (T (T.singularBasis hn i)) (T (T.singularBasis hn j)) = 0 := by
  rw [inner_apply_singularBasis, (T.singularBasis hn).orthonormal.inner_eq_zero h, mul_zero]

theorem norm_apply_singularBasis (i : Fin n) :
    ‖T (T.singularBasis hn i)‖ = T.singularValues i := by
  have h := T.inner_apply_singularBasis hn (T.singularBasis hn i) i
  rw [inner_self_eq_norm_sq_to_K, orthonormal_iff_ite.mp (T.singularBasis hn).orthonormal,
    ite_eq_left rfl, mul_one] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)]
  exact_mod_cast h

theorem exists_left_singularBasis (hm : finrank 𝕜 F = m) :
    ∃ f : OrthonormalBasis (Fin m) 𝕜 F,
      ∀ i : Fin n, T (T.singularBasis hn i) =
        if h : i.val < m then (T.singularValues i : 𝕜) • f ⟨i, h⟩ else 0 := by
  let s : Set (Fin m) := {i | T.singularValues i ≠ 0}
  let v (i : Fin m) : F :=
    if h : i.val < n then (T.singularValues i : 𝕜)⁻¹ • T (T.singularBasis hn ⟨i, h⟩) else 0
  have lt (i : s) : i.val.val < n :=
    lt_of_not_ge fun h => i.property (T.singularValues_of_finrank_le (hn.trans_le h))
  have hv : Orthonormal 𝕜 (s.domRestrict v) := by
    constructor
    · intro i
      change ‖v i‖ = 1
      dsimp only [v]
      rw [dite_eq_left (lt i), norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (T.singularValues_nonneg _), norm_apply_singularBasis]
      exact inv_mul_cancel₀ i.property
    · intro i j hij
      change inner 𝕜 (v i) (v j) = 0
      dsimp only [v]
      rw [dite_eq_left (lt i), dite_eq_left (lt j), inner_smul_left, inner_smul_right,
        orthogonal_apply_singularBasis, mul_zero, mul_zero]
      exact fun h => hij (Subtype.ext (Fin.ext (congrArg (@Fin.val n) h)))
  obtain ⟨f, hf⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hm)

  refine ⟨f, fun i => ?_⟩
  by_cases hi : T.singularValues i = 0
  · rw [norm_eq_zero.mp ((T.norm_apply_singularBasis hn i).trans hi)]
    simp [hi]
  have him : i.val < m :=
    (lt_of_not_ge (mt T.singularValues_eq_zero_iff_le_finrank_range.mpr hi)).trans_le
      (T.range.finrank_le.trans_eq hm)
  rw [dite_eq_left him, hf _ hi]
  dsimp only [v]
  rw [dite_eq_left i.isLt, smul_inv_smul₀ (by exact_mod_cast hi)]

end

theorem exists_svd (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m) :
    ∃ (e : OrthonormalBasis (Fin n) 𝕜 E) (f : OrthonormalBasis (Fin m) 𝕜 F),
      ∀ i : Fin n, T (e i) =
        if h : i.val < m then (T.singularValues i : 𝕜) • f ⟨i, h⟩ else 0 :=
  ⟨T.singularBasis hn, T.exists_left_singularBasis hn hm⟩

theorem exists_svd_same (hn : finrank 𝕜 E = n) (hn' : finrank 𝕜 F = n) :
    ∃ (e : OrthonormalBasis (Fin n) 𝕜 E) (f : OrthonormalBasis (Fin n) 𝕜 F),
      ∀ i : Fin n, T (e i) = (T.singularValues i : 𝕜) • f i := by
  obtain ⟨e, f, h⟩ := T.exists_svd hn hn'
  exact ⟨e, f, fun i => by rw [h, dite_eq_left i.isLt]⟩

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem exists_svd_matrix (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m)
    (σ : ι ≃ Fin n) (τ : κ ≃ Fin m) :
    ∃ (e : OrthonormalBasis ι 𝕜 E) (f : OrthonormalBasis κ 𝕜 F),
      toMatrix e.toBasis f.toBasis T =
        Matrix.of (fun j i => if (τ j).val = (σ i).val then (T.singularValues (σ i) : 𝕜) else 0) := by
  obtain ⟨e, f, h⟩ := T.exists_svd hn hm
  refine ⟨e.reindex σ.symm, f.reindex τ.symm, ?_⟩
  ext j i

  simp only [toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_reindex, Function.comp_apply,
    Equiv.symm_symm, Matrix.of_apply]
  rw [h]
  split
  · rw [inner_smul_right, orthonormal_iff_ite.mp f.orthonormal]
    simp [Fin.ext_iff]
  · rename_i hi
    rw [inner_zero_right, ite_eq_right]
    exact fun he => hi (he ▸ (τ j).isLt)

open _root_.Matrix (unitaryGroup)

theorem toMatrix_svd (a : OrthonormalBasis ι 𝕜 E) (b : OrthonormalBasis κ 𝕜 F)
    (σ : ι ≃ Fin n) (τ : κ ≃ Fin m) :
    ∃ (U : unitaryGroup κ 𝕜) (V : unitaryGroup ι 𝕜),
      toMatrix a.toBasis b.toBasis T =
        U.val * Matrix.of (fun j i => if (τ j).val = (σ i).val
          then (T.singularValues (σ i) : 𝕜) else 0) * V.val := by
  obtain ⟨e, f, h⟩ := T.exists_svd_matrix
    (by rw [finrank_eq_card_basis a.toBasis, Fintype.card_congr σ, Fintype.card_fin])
    (by rw [finrank_eq_card_basis b.toBasis, Fintype.card_congr τ, Fintype.card_fin]) σ τ
  refine ⟨⟨_, b.toMatrix_orthonormalBasis_mem_unitary f⟩,
    ⟨_, e.toMatrix_orthonormalBasis_mem_unitary a⟩, ?_⟩
  rw [← h]
  simpa only [OrthonormalBasis.coe_toBasis] using (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    a.toBasis e.toBasis b.toBasis f.toBasis T).symm

end OAI.NumberTheory.Langlands.LinearMap

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix
open Langlands

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n m : ℕ}

/-- Singular value decomposition, with row/column enumeration specified. -/
theorem exists_svd (A : Matrix κ ι 𝕜) (τ : κ ≃ Fin m) (σ : ι ≃ Fin n) :
    ∃ (U : unitaryGroup κ 𝕜) (V : unitaryGroup ι 𝕜),
      A = U.val * Matrix.of (fun j i => if (τ j).val = (σ i).val
        then (A.toEuclideanLin.singularValues (σ i) : 𝕜) else 0) * V.val := by
  obtain ⟨U, V, h⟩ := A.toEuclideanLin.toMatrix_svd
    (EuclideanSpace.basisFun _ _) (EuclideanSpace.basisFun _ _) σ τ
  exact ⟨U, V, by simpa only [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using h⟩

theorem exists_svd_diagonal (A : Matrix ι ι 𝕜) (σ : ι ≃ Fin n) :
    ∃ (U V : unitaryGroup ι 𝕜),
      A = U.val * diagonal (fun i => (A.toEuclideanLin.singularValues (σ i) : 𝕜)) * V.val := by
  obtain ⟨U, V, h⟩ := A.exists_svd σ σ
  refine ⟨U, V, h.trans ?_⟩
  congr 2
  ext i j
  simp [diagonal_apply, ← Fin.ext_iff]
  split
  · subst j; rfl
  · rfl

end OAI.NumberTheory.Langlands.Matrix
