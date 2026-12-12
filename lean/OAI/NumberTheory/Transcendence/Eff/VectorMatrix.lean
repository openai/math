module

public import OAI.NumberTheory.Transcendence.Eff.VectorBasis
public import OAI.NumberTheory.Transcendence.Eff.Matrix
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Effective linear maps as matrices
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

open Module (Basis)

local macro "VCR " R:ident x:ident* ", " b:term : term =>
  `(VIDX $R, ALL [CommSemiring $R], VMOD $R $x*, $b)

@[effect] theorem matrix_ofLinearEquiv :
    Can (ALL (R : Type*) [Semiring R], VMOD R M, VIDX m n,
      getE (Matrix.ofLinearEquiv R (m := m) (n := n) (α := M))) := by
  eff_intro' R M m n
  eff_change getE (@Matrix.of m n M)
  eff

@[effect] theorem matrix_reindexLinearEquiv :
    Can (ALL (R : Type*) [Semiring R], VMOD R M, VIDX m n m' n',
      INPUT (e : m ≃ m') (f : n ≃ n'), getE (Matrix.reindexLinearEquiv R M e f)) := by
  eff_intro' R M m n m' n' e f
  eff_change getE (Matrix.reindex (α := M) e f)
  eff

@[effect] theorem data_matrix :
    Can (VSR R M, VIDX m n, addOps R ⟶ₑ getE (0 : M) ⟶ₑ finData m ⟶ₑ finData n ⟶ₑ
      basisData R M ⟶ₑ basisData R (Matrix m n M)) := by
  eff_intro' R M m n
  eff_apply data_equiv (e := Matrix.ofLinearEquiv R) <;> eff

@[effect] theorem basis_toMatrix :
    Can (VCR R M, VIDX m n, decEqE m ⟶ₑ addOps R ⟶ₑ
      INPUT (b : Basis m R M) (v : n → M), getE (b.toMatrix v)) := by
  eff_intro' R M m n b v i j
  rw [Basis.toMatrix_apply]
  eff

@[effect] theorem matrix_mulVecLin :
    Can (VCR R, VIDX m n, ALL [Fintype n],
      finData n ⟶ₑ semiringOps R ⟶ₑ INPUT A : Matrix m n R, getE A.mulVecLin) := by
  eff_intro' R m n A x
  eff_change getE (A.mulVec x)
  eff

@[effect] theorem matrix_vecMulLinear :
    Can (VSR R, VIDX m n, ALL [Fintype m],
      finData m ⟶ₑ semiringOps R ⟶ₑ INPUT A : Matrix m n R, getE A.vecMulLinear) := by
  eff_intro' R m n A x
  eff_change getE (A.vecMul x)
  eff

@[effect] theorem linear_toMatrix' :
    Can (VCR R, VIDX m n, ALL [Fintype n] [DecidableEq n],
      finData n ⟶ₑ semiringOps R ⟶ₑ
      getE (LinearMap.toMatrix' (m := m) (n := n) (R := R))) := by
  eff_intro' R m n
  eff_split
  · eff_intro f i j
    eff_change getE (LinearMap.toMatrix' f i j)
    rw [LinearMap.toMatrix'_apply]
    eff
  · eff_intro A
    eff_change getE A.mulVecLin
    eff

@[effect] theorem matrix_toLin' :
    Can (VCR R, VIDX m n, ALL [Fintype n] [DecidableEq n],
      finData n ⟶ₑ semiringOps R ⟶ₑ
      getE (Matrix.toLin' (m := m) (n := n) (R := R))) := by
  unfold Matrix.toLin'
  eff

@[effect] theorem linear_toMatrix_coe :
    Can (VCR R M N, VIDX m n, ALL [Fintype n] [DecidableEq n] [Finite m],
      decEqE m ⟶ₑ addOps R ⟶ₑ
      INPUT (b : Basis n R M) (c : Basis m R N), getE ⇑(LinearMap.toMatrix b c)) := by
  eff_intro' R M N m n b c f i j
  rw [LinearMap.toMatrix_apply]
  eff

@[effect] theorem linear_toMatrix :
    Can (VCR R M N, VIDX m n, ALL [Fintype n] [DecidableEq n] [Finite m],
      finData m ⟶ₑ finData n ⟶ₑ semiringOps R ⟶ₑ addOps N ⟶ₑ smulOps R N ⟶ₑ
      INPUT (b : Basis n R M) (c : Basis m R N), getE (LinearMap.toMatrix b c)) := by
  eff_intro' R M N m n b c
  eff_split
  · eff_change getE ⇑(LinearMap.toMatrix b c)
    eff
  · eff_intro A x
    eff_change getE (c.equivFun.symm (A.mulVec (b.repr x)))
    eff

@[effect] theorem matrix_toLin :
    Can (VCR R M N, VIDX m n, ALL [Fintype n] [DecidableEq n] [Finite m],
      finData m ⟶ₑ finData n ⟶ₑ semiringOps R ⟶ₑ addOps N ⟶ₑ smulOps R N ⟶ₑ
      INPUT (b : Basis n R M) (c : Basis m R N), getE (Matrix.toLin b c)) := by
  unfold Matrix.toLin
  eff

end OAI.NumberTheory.Transcendence.Effective.Vector
