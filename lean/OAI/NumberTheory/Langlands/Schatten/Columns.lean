module

public import OAI.NumberTheory.Langlands.Schatten.HS.HSHilbert
public import OAI.NumberTheory.Langlands.Schatten.RankOne

/-! # Columns equivalence for Hilbert–Schmidt operators -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable {ι : Type*} [CompleteSpace E] [CompleteSpace F]

namespace HS

theorem columns_rankOne_basis [DecidableEq ι] (b : HilbertBasis ι 𝕜 E) (y : F) (i : ι) :
    columns b (rankOne 𝕜 y (b i)) = lp.single 2 i y := by
  ext j
  rw [columns_apply, val_rankOne, InnerProductSpace.rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal]
  obtain rfl | h := eq_or_ne j i
  · rw [lp.single_apply_self, ite_eq_left rfl, one_smul]
  · rw [lp.single_apply_ne _ _ _ h, ite_eq_right (Ne.symm h), zero_smul]

theorem columns_surjective (b : HilbertBasis ι 𝕜 E) :
    Function.Surjective (columns (F := F) b) := by
  classical
  intro y
  refine (columns (F := F) b).isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (lp.hasSum_single (by norm_num) y) ?_
  refine Eventually.of_forall fun s => ⟨∑ i ∈ s, rankOne 𝕜 (y i) (b i), ?_⟩
  simp only [map_sum, columns_rankOne_basis]

/-- Column isometry onto ℓ². -/
def columnsEquiv (b : HilbertBasis ι 𝕜 E) :
    HS 𝕜 E F ≃ₗᵢ[𝕜] lp (fun _ : ι => F) 2 :=
  LinearIsometryEquiv.ofSurjective (columns b) (columns_surjective b)

theorem columnsEquiv_apply (b : HilbertBasis ι 𝕜 E) (T : HS 𝕜 E F) :
    columnsEquiv b T = columns b T := rfl

@[simp] theorem columnsEquiv_apply_apply (b : HilbertBasis ι 𝕜 E) (T : HS 𝕜 E F) (i : ι) :
    columnsEquiv b T i = T.val (b i) := rfl

@[simp] theorem columnsEquiv_symm_val_basis (b : HilbertBasis ι 𝕜 E)
    (y : lp (fun _ : ι => F) 2) (i : ι) :
    ((columnsEquiv b).symm y).val (b i) = y i := by
  rw [← columnsEquiv_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Expand by columns in Hilbert–Schmidt norm. -/
theorem hasSum_rankOne (T : HS 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i => rankOne 𝕜 (T.val (b i)) (b i)) T := by
  classical
  rw [← (columns (F := F) b).isometry.isEmbedding.isInducing.hasSum_iff]
  simp only [Function.comp_def, columns_rankOne_basis]
  exact lp.hasSum_single (by norm_num) (columns b T)

theorem inner_rankOne_left (y : F) (x : E) (T : HS 𝕜 E F) :
    inner 𝕜 (rankOne 𝕜 y x) T = inner 𝕜 y (T.val x) := by
  let b := basis 𝕜 E
  refine (hasSum_inner (rankOne 𝕜 y x) T b).unique
    (((innerSL 𝕜 y).hasSum (T.val.hasSum (b.hasSum_repr x))).congr_fun fun i => ?_)
  rw [val_rankOne, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_conj_symm, innerSL_apply_apply, map_smul, inner_smul_right,
    HilbertBasis.repr_apply_apply]

theorem inner_rankOne_right (T : HS 𝕜 E F) (y : F) (x : E) :
    inner 𝕜 T (rankOne 𝕜 y x) = inner 𝕜 (T.val x) y := by
  rw [← inner_conj_symm, inner_rankOne_left, inner_conj_symm]

end HS

/-- Expand by columns in operator norm. -/
theorem IsHS.hasSum_rankOne {T : E →L[𝕜] F} (h : IsHS T) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i => InnerProductSpace.rankOne 𝕜 (T (b i)) (b i)) T := by
  simpa only [HS.valL_apply, HS.val_rankOne, val_toHS] using
    (HS.valL 𝕜 E F).hasSum (h.toHS.hasSum_rankOne b)

end OAI.NumberTheory.Langlands.Schatten
