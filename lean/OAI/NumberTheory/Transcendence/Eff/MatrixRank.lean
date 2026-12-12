module

public import OAI.NumberTheory.Transcendence.Eff.Matrix
public import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Matrix rank and range tests

Using `Shared.Rank` (which adapts code from OAI).
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Matrix

universe u v w z

@[effect] lemma can_matrix_rank :
    Can (ALL (m : Type u) (n : Type v) (K : Type z)
      [Fintype m] [Fintype n] [ERep m] [ERep n] [Field K] [ERep K],
      finData m ⟶ₑ finData n ⟶ₑ ringOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT A : Matrix m n K, getE A.rank) := by
  eff_intro' m n K A
  eff_have : INPUT r, getE (r ≤ A.rank)
  · eff_intro r
    rw [le_rank_iff_minor]
    eff
  eff_search_eq fun r => r ≤ A.rank ∧ ¬r+1 ≤ A.rank
  · omega
  · eff
  · eff

@[effect] lemma can_injective_mulVec :
    Can (ALL (m : Type u) (n : Type v) (K : Type z)
      [Fintype m] [Fintype n] [ERep m] [ERep n] [Field K] [ERep K],
      finData m ⟶ₑ finData n ⟶ₑ ringOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT A : Matrix m n K, getE (Function.Injective A.mulVec)) := by
  eff_intro' m n K A
  rw [injective_mulVec_iff_rank]
  eff

@[effect] lemma can_surjective_mulVec :
    Can (ALL (m : Type u) (n : Type v) (K : Type z)
      [Fintype m] [Fintype n] [ERep m] [ERep n] [Field K] [ERep K],
      finData m ⟶ₑ finData n ⟶ₑ ringOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT A : Matrix m n K, getE (Function.Surjective A.mulVec)) := by
  eff_intro' m n K A
  rw [surjective_mulVec_iff_rank]
  eff

@[effect] lemma can_range_le :
    Can (ALL (m : Type u) (n : Type v) (p : Type w) (K : Type z)
      [Fintype m] [Fintype n] [Fintype p] [ERep m] [ERep n] [ERep p] [Field K] [ERep K],
      finData m ⟶ₑ finData n ⟶ₑ finData p ⟶ₑ ringOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (A : Matrix m n K) (B : Matrix m p K),
        getE (A.mulVecLin.range ≤ B.mulVecLin.range)) := by
  eff_intro' m n p K A B
  rw [range_le_iff_rank]
  eff

@[effect] lemma can_range_eq :
    Can (ALL (m : Type u) (n : Type v) (p : Type w) (K : Type z)
      [Fintype m] [Fintype n] [Fintype p] [ERep m] [ERep n] [ERep p] [Field K] [ERep K],
      finData m ⟶ₑ finData n ⟶ₑ finData p ⟶ₑ ringOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (A : Matrix m n K) (B : Matrix m p K),
        getE (A.mulVecLin.range = B.mulVecLin.range)) := by
  eff_intro' m n p K A B
  rw [le_antisymm_iff]
  eff

@[effect] lemma can_mem_mulVecLin_range :
    Can (ALL (m : Type u) (n : Type v) (K : Type z)
      [Fintype m] [Fintype n] [ERep m] [ERep n] [Field K] [ERep K],
      finData m ⟶ₑ finData n ⟶ₑ ringOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (A : Matrix m n K) (x : m → K), getE (x ∈ A.mulVecLin.range)) := by
  eff_intro' m n K A x
  have hf : (replicateCol Unit x).mulVecLin.range ≤ A.mulVecLin.range ↔
      x ∈ A.mulVecLin.range := by
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff]
    rfl
  rw [← hf]
  eff

end OAI.NumberTheory.Transcendence.Effective
