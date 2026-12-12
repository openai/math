module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Box
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Basic rank identifications

Rank API and concatenation of rows; see also `Rank`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

/-! ## Extension to a basis -/

lemma exists_sum_basis {x : J → V} (h : LinearIndependent K x)
    [FiniteDimensional K V] :
    ∃ (I : Type) (_ : Fintype I) (b : Basis (J ⊕ I) K V), ∀ j, b (.inl j) = x j := by
  have := ((Basis.sumExtend h).linearIndependent.comp _ Sum.inr_injective).finite
  refine ⟨_, ?_, Basis.sumExtend h, fun j => ?_⟩
  · exact Fintype.ofFinite _
  · simp only [Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
    rfl


variable {A B : Tests K L V}

/-! ## Rank -/

lemma rank_eq_matrix [Fintype J] (A : Tests K L V) (b : Basis J K V) :
    A.rank = (Matrix.of fun i j => A.row i (b j)).rank := by
  let e := (b.constr (M' := L) L).symm
  rw [Matrix.rank_eq_finrank_span_row, rank, ← e.finrank_map_eq, Submodule.map_span, ← Set.range_comp]
  have : e.toLinearMap ∘ A.row = (Matrix.of fun i j => A.row i (b j)).row := by
    ext i j
    exact Basis.constr_symm_apply _ _ _ _
  rw [this]

lemma rank_matrix [Fintype d] (A : Tests K L (d → K)) :
    A.matrix.rank = A.rank := by
  have : A.matrix = Matrix.of (fun i j => A.row i (Pi.basisFun K d j)) :=
    Matrix.ext A.matrix_apply
  rw [this, rank_eq_matrix A (Pi.basisFun K d)]

lemma rank_ofMatrix (K : Type) [Field K] [Algebra K L] [Fintype d] [Finite J]
    (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).rank = M.rank := by
  rw [← rank_matrix, matrix_ofMatrix]

lemma rank_eq_span_range (A : Tests K L V) [FiniteDimensional K V] :
    A.rank = finrank L (Submodule.span L (Set.range fun x i => A.row i x)) := by
  let b := finBasis K V
  let f := LinearMap.pi A.row
  rw [A.rank_eq_matrix b, Matrix.rank_eq_finrank_span_cols]
  change finrank L (Submodule.span L (Set.range (f ∘ b))) =
    finrank L (Submodule.span L (Set.range f))
  have h : Submodule.span L (Set.range (f ∘ b)) = Submodule.span L (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [← b.sum_repr x, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, ← IsScalarTower.algebraMap_smul L]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [h]

lemma rank_le_dim (A : Tests K L V) [FiniteDimensional K V] :
    A.rank ≤ finrank K V :=
  (Submodule.finrank_le _).trans (finrank_linearMap_self K L V).le

/-! ## Concatenation -/

lemma DefinedOver.append {E : IntermediateField K L} (ha : A.DefinedOver E) (hb : B.DefinedOver E) :
    (A.append B).DefinedOver E := by
  rintro (i|i)
  · exact ha i
  · exact hb i

lemma Spans.append_right (ha : A.Spans) (B : Tests K L V) : (A.append B).Spans := by
  refine top_unique (ha.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inl i,rfl⟩

lemma Spans.append_left (hb : B.Spans) (A : Tests K L V) : (A.append B).Spans := by
  refine top_unique (hb.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inr i,rfl⟩

lemma append_comp (A B : Tests K L V) (f : W →ₗ[K] V) :
    (A.append B).comp f = (A.comp f).append (B.comp f) := by
  unfold append comp
  congr 1
  funext i
  cases i <;> rfl

lemma append_restrict (A B : Tests K L V) (U : Submodule K V) :
    (A.append B).restrict U = (A.restrict U).append (B.restrict U) :=
  append_comp _ _ _

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
