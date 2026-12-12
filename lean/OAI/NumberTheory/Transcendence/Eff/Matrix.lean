module

public import OAI.NumberTheory.Transcendence.Eff.MoreTools
public import OAI.NumberTheory.Transcendence.Eff.AlgOps
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Matrix operations

Matrix representation is indexed access; `eff` can introduce and use its
arguments as for functions.
Typically use `Matrix.of` when constructing a matrix.

For particularly complex signatures (e.g. many matrix arguments),
synthesizing the `ERep` instance may require increasing
`synthInstance.maxSize` (e.g. 512).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Matrix

universe u v w z z' z'' z'''

@[effect] theorem can_matrix_of :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      getE (@Matrix.of m n R)) := by
  eff_intro' m n R
  eff_change getE (Equiv.refl (m → n → R))
  eff

example : Eff (fun (i : ℕ) => Matrix.of (fun j k : ℕ => i+j+k)) := by eff

@[effect] theorem can_matrix_eq :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      listAll m ⟶ₑ listAll n ⟶ₑ decEqE R ⟶ₑ decEqE (Matrix m n R)) := by
  eff_intro' m n R a b
  rw [← Matrix.ext_iff]
  eff

@[effect] theorem can_matrix_semiEq :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      listAll m ⟶ₑ listAll n ⟶ₑ semiEqE R ⟶ₑ semiEqE (Matrix m n R)) := by
  eff_intro' m n R a b
  rw [← Matrix.ext_iff]
  eff

@[effect] theorem can_matrix_enumerate :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      finData m ⟶ₑ finData n ⟶ₑ enumerate R ⟶ₑ enumerate (Matrix m n R)) := by
  eff_intro' m n R
  eff_change enumerate (m → n → R)
  eff

@[effect] theorem can_matrix_listAll :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      finData m ⟶ₑ finData n ⟶ₑ listAll R ⟶ₑ listAll (Matrix m n R)) := by
  eff_intro' m n R
  eff_change listAll (m → n → R)
  eff

@[effect] theorem can_matrix_zero :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R] [Zero R],
      getE (0 : R) ⟶ₑ getE (0 : Matrix m n R)) := by
  eff_intro' m n R i j
  rw [Matrix.zero_apply]
  eff

@[effect] theorem can_matrix_add :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R] [Add R],
      getE (fun x y : R => x + y) ⟶ₑ getE (fun x y : Matrix m n R => x + y)) := by
  eff_intro' m n R x y i j
  rw [Matrix.add_apply]
  eff

@[effect] theorem can_matrix_sub :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R] [Sub R],
      getE (fun x y : R => x - y) ⟶ₑ getE (fun x y : Matrix m n R => x - y)) := by
  eff_intro' m n R x y i j
  rw [Matrix.sub_apply]
  eff

@[effect] theorem can_matrix_neg :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R] [Neg R],
      getE (fun x : R => -x) ⟶ₑ getE (fun x : Matrix m n R => -x)) := by
  eff_intro' m n R x i j
  rw [Matrix.neg_apply]
  eff

@[effect] theorem can_matrix_smul :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) (S : Type z)
      [ERep m] [ERep n] [ERep R] [ERep S] [SMul S R],
      smulOps S R ⟶ₑ smulOps S (Matrix m n R)) := by
  eff_intro' m n R S x y i j
  rw [Matrix.smul_apply]
  eff

/-! ## Shapes -/

@[effect] theorem can_matrix_transpose :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      getE (@Matrix.transpose m n R)) := by
  eff_expand Matrix.transpose
  eff

@[effect] theorem can_matrix_row :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      getE (@Matrix.row m n R)) := by
  eff_expand Matrix.row
  eff

@[effect] theorem can_matrix_col :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R],
      getE (@Matrix.col m n R)) := by
  eff_expand Matrix.col
  eff

@[effect] theorem can_matrix_diag :
    Can (ALL (n : Type u) (R : Type v) [ERep n] [ERep R],
      getE (@Matrix.diag n R)) := by
  eff_expand Matrix.diag
  eff

@[effect] theorem can_matrix_map :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) (S : Type z)
      [ERep m] [ERep n] [ERep R] [ERep S],
      getE (@Matrix.map m n R S)) := by
  eff_expand Matrix.map
  eff

@[effect] theorem can_matrix_replicateRow :
    Can (ALL (n : Type u) (R : Type v) (m : Type w) [ERep n] [ERep R] [ERep m],
      getE (@Matrix.replicateRow n R m)) := by
  eff_expand Matrix.replicateRow
  eff

@[effect] theorem can_matrix_replicateCol :
    Can (ALL (n : Type u) (R : Type v) (m : Type w) [ERep n] [ERep R] [ERep m],
      getE (@Matrix.replicateCol n R m)) := by
  eff_expand Matrix.replicateCol
  eff

@[effect] theorem can_matrix_submatrix :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.submatrix l m n o R)) := by
  eff_expand Matrix.submatrix
  eff

@[effect] theorem can_matrix_reindex :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.reindex l m n o R)) := by
  eff_expand Matrix.reindex
  eff

set_option synthInstance.maxSize 512 in
@[effect] theorem can_matrix_fromBlocks :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.fromBlocks l m n o R)) := by
  eff_expand Matrix.fromBlocks
  eff

@[effect] theorem can_matrix_toBlocks₁₁ :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.toBlocks₁₁ l m n o R)) := by
  eff_expand Matrix.toBlocks₁₁
  eff

@[effect] theorem can_matrix_toBlocks₁₂ :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.toBlocks₁₂ l m n o R)) := by
  eff_expand Matrix.toBlocks₁₂
  eff

@[effect] theorem can_matrix_toBlocks₂₁ :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.toBlocks₂₁ l m n o R)) := by
  eff_expand Matrix.toBlocks₂₁
  eff

@[effect] theorem can_matrix_toBlocks₂₂ :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (o : Type z) (R : Type z')
      [ERep l] [ERep m] [ERep n] [ERep o] [ERep R],
      getE (@Matrix.toBlocks₂₂ l m n o R)) := by
  eff_expand Matrix.toBlocks₂₂
  eff

@[effect] theorem can_matrix_fromRows :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z)
      [ERep R] [ERep l] [ERep m] [ERep n],
      getE (@Matrix.fromRows R l m n)) := by
  eff_expand Matrix.fromRows
  eff

@[effect] theorem can_matrix_fromCols :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z)
      [ERep R] [ERep l] [ERep m] [ERep n],
      getE (@Matrix.fromCols R l m n)) := by
  eff_expand Matrix.fromCols
  eff

@[effect] theorem can_matrix_toCols₁ :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z)
      [ERep R] [ERep l] [ERep m] [ERep n],
      getE (@Matrix.toCols₁ R l m n)) := by
  eff_expand Matrix.toCols₁
  eff

@[effect] theorem can_matrix_toCols₂ :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z)
      [ERep R] [ERep l] [ERep m] [ERep n],
      getE (@Matrix.toCols₂ R l m n)) := by
  eff_expand Matrix.toCols₂
  eff

@[effect] theorem can_matrix_toRows₁ :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z)
      [ERep R] [ERep l] [ERep m] [ERep n],
      getE (@Matrix.toRows₁ R l m n)) := by
  eff_expand Matrix.toRows₁
  eff

@[effect] theorem can_matrix_toRows₂ :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z)
      [ERep R] [ERep l] [ERep m] [ERep n],
      getE (@Matrix.toRows₂ R l m n)) := by
  eff_expand Matrix.toRows₂
  eff

@[effect] theorem can_matrix_kroneckerMap :
    Can (ALL (R : Type u) (S : Type v) (T : Type w) (l : Type
      z) (m : Type z') (n : Type z'') (o : Type z''')
      [ERep R] [ERep S] [ERep T] [ERep l] [ERep m] [ERep n] [ERep o],
      getE (@Matrix.kroneckerMap R S T l m n o)) := by
  eff_expand Matrix.kroneckerMap
  eff

@[effect] theorem can_matrix_diagonal :
    Can (ALL (n : Type u) (R : Type v) [ERep n] [ERep R] [DecidableEq n] [Zero R],
      decEqE n ⟶ₑ getE (0 : R) ⟶ₑ getE (@Matrix.diagonal n R _ _)) := by
  eff_expand Matrix.diagonal
  eff

@[effect] theorem can_matrix_single :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [DecidableEq m] [DecidableEq n] [Zero R],
      decEqE m ⟶ₑ decEqE n ⟶ₑ getE (0 : R) ⟶ₑ getE (@Matrix.single m n R _ _ _)) := by
  eff_expand Matrix.single
  eff

@[effect] theorem can_matrix_updateRow :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [DecidableEq m],
      decEqE m ⟶ₑ getE (@Matrix.updateRow m n R _)) := by
  eff_expand Matrix.updateRow
  eff

@[effect] theorem can_matrix_updateCol :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [DecidableEq n],
      decEqE n ⟶ₑ getE (@Matrix.updateCol m n R _)) := by
  eff_expand Matrix.updateCol
  eff

@[effect] theorem can_matrix_blockDiagonal :
    Can (ALL (m : Type u) (n : Type v) (o : Type w) (R : Type z)
      [ERep m] [ERep n] [ERep o] [ERep R] [DecidableEq o] [Zero R],
      decEqE o ⟶ₑ getE (0 : R) ⟶ₑ getE (@Matrix.blockDiagonal m n o R _ _)) := by
  eff_expand Matrix.blockDiagonal
  eff

@[effect] theorem can_matrix_kronecker :
    Can (ALL (R : Type u) (l : Type v) (m : Type w) (n : Type z) (o : Type z')
      [ERep R] [ERep l] [ERep m] [ERep n] [ERep o] [Mul R],
      getE (fun x y : R => x * y) ⟶ₑ getE (@Matrix.kronecker R l m n o _)) := by
  eff_expand Matrix.kronecker
  eff

@[effect] theorem can_matrix_vecMulVec :
    Can (ALL (m : Type u) (n : Type v) (R : Type w) [ERep m] [ERep n] [ERep R] [Mul R],
      getE (fun x y : R => x * y) ⟶ₑ getE (@Matrix.vecMulVec m n R _)) := by
  eff_expand Matrix.vecMulVec
  eff

@[effect] theorem can_matrix_one :
    Can (ALL (n : Type u) (R : Type v) [ERep n] [ERep R] [DecidableEq n] [Zero R] [One R],
      decEqE n ⟶ₑ getE (0 : R) ⟶ₑ getE (1 : R) ⟶ₑ getE (1 : Matrix n n R)) := by
  eff_intro' n R i j
  rw [Matrix.one_apply]
  eff

@[effect] theorem can_matrix_algebraMap :
    Can (ALL (n : Type u) (R : Type v) (S : Type w)
      [ERep n] [ERep R] [ERep S] [DecidableEq n] [Fintype n]
      [Semiring R] [CommSemiring S] [Algebra S R],
      decEqE n ⟶ₑ getE (0 : R) ⟶ₑ getE (algebraMap S R) ⟶ₑ
      getE (algebraMap S (Matrix n n R))) := by
  eff_intro' n R S s
  rw [Matrix.algebraMap_eq_diagonal]
  eff

@[effect] theorem can_matrix_scalar :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [DecidableEq n] [Fintype n] [Semiring R],
      decEqE n ⟶ₑ getE (0 : R) ⟶ₑ getE (@Matrix.scalar R _ n _ _)) := by
  eff_intro' n R x
  rw [Matrix.scalar_apply]
  eff

@[effect] theorem can_matrix_mapMatrix :
    Can (ALL (n : Type u) (R : Type v) (S : Type w)
      [ERep n] [ERep R] [ERep S] [DecidableEq n] [Fintype n]
      [NonAssocSemiring R] [NonAssocSemiring S],
      getE (@RingHom.mapMatrix n R S _ _ _ _)) := by
  eff_intro' n R S φ x
  rw [RingHom.mapMatrix_apply]
  eff

/-! ## Basic linear algebra -/

private theorem univSum :
    Can (ALL (ι : Type u) (R : Type v) [ERep ι] [ERep R] [Fintype ι] [AddCommMonoid R],
      finData ι ⟶ₑ addOps R ⟶ₑ getE (fun f : ι → R => ∑ i, f i)) := by
  classical
  eff_intro' ι R f
  eff_obtain l hl := can_listAll_nodup ι
  · eff
  eff_via (l.map f).sum
  · eff
  · rw [← List.sum_toFinset f hl.2, Finset.eq_univ_of_forall (s := l.toFinset)
      (fun i => List.mem_toFinset.mpr (hl.1 i))]

attribute [local effect] univSum

@[effect] theorem can_matrix_trace :
    Can (ALL (n : Type u) (R : Type v) [ERep n] [ERep R] [Fintype n] [AddCommMonoid R],
      finData n ⟶ₑ addOps R ⟶ₑ getE (@Matrix.trace n R _ _)) := by
  eff_expand Matrix.trace
  eff

@[effect] theorem can_matrix_dotProd :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [Mul R] [AddCommMonoid R],
      finData n ⟶ₑ addOps R ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      getE (@dotProduct n R _ _ _)) := by
  eff_expand dotProduct
  eff

@[effect] theorem can_matrix_mul :
    Can (ALL (l : Type u) (m : Type v) (n : Type w) (R : Type z)
      [ERep l] [ERep m] [ERep n] [ERep R] [Fintype m] [Mul R] [AddCommMonoid R],
      finData m ⟶ₑ addOps R ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      getE (fun (A : Matrix l m R) (B : Matrix m n R) => A * B)) := by
  eff_intro' l m n R A B i j
  rw [Matrix.mul_apply']
  eff

@[effect] theorem can_matrix_mulVec :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [Fintype n] [NonUnitalNonAssocSemiring R],
      finData n ⟶ₑ addOps R ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      getE (@Matrix.mulVec m n R _ _)) := by
  eff_expand Matrix.mulVec
  eff

@[effect] theorem can_matrix_vecMul :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [Fintype m] [NonUnitalNonAssocSemiring R],
      finData m ⟶ₑ addOps R ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      getE (@Matrix.vecMul m n R _ _)) := by
  eff_expand Matrix.vecMul
  eff

private theorem finDet :
    Can (ALL (R : Type u) [ERep R] [CommRing R], ringOps R ⟶ₑ
      INPUT n, getE (det : Matrix (Fin n) (Fin n) R → R)) := by
  eff_intro' R
  eff_apply can_nat_induction
  · eff_intro A
    rw [Matrix.det_fin_zero]
    eff
  · eff_intro' n A
    rw [Matrix.det_succ_row_zero]
    eff

@[effect] theorem can_matrix_det :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      finData n ⟶ₑ ringOps R ⟶ₑ getE (det : Matrix n n R → R)) := by
  eff_intro' n R A
  eff_obtain d e := can_equiv_fin n
  · eff
  rw [← det_submatrix_equiv_self e]
  eff_apply finDet R d <;> eff

@[effect] theorem can_matrix_adjugate :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      finData n ⟶ₑ ringOps R ⟶ₑ getE (adjugate : Matrix n n R → _)) := by
  eff_intro' n R A i j
  rw [Matrix.adjugate_apply]
  eff

example :
    Can (ALL (n : Type) [ERep n] [DecidableEq n] [Fintype n],
      finData n ⟶ₑ semiringOps (Matrix n n ℕ) ∧ₑ
      getE (fun (M : Matrix n n ℕ) => (1 - M^2) *ᵥ 0)) := by eff

/-! ## Multiplicative maps

As with `RingHom`, the automation direction is from the bundled hom
to application. -/

instance repMonoidHom {A : Type u} {B : Type v} [MulOne A] [MulOne B] [ERep A] [ERep B] :
    ERep (A →* B) := .via fun f => ⇑f

instance repMulEquiv {A : Type u} {B : Type v} [Mul A] [Mul B] [ERep A] [ERep B] :
    ERep (A ≃* B) := .via fun f => (⇑f, ⇑f.symm)

@[effect low] theorem can_monoidHom_coe :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B] [MulOne A] [MulOne B],
      INPUT f : A →* B, getE (⇑f)) := by
  eff_intro' A B (f,h)
  eff_apply h

@[effect] theorem can_monoidHom_id :
    Can (ALL (A : Type u) [ERep A] [MulOne A],
      getE (MonoidHom.id A)) := by
  eff_intro' A (x,h)
  eff_apply h

@[effect] theorem can_monoidHom_comp :
    Can (ALL (A : Type u) (B : Type v) (C : Type w)
      [ERep A] [ERep B] [ERep C] [MulOne A] [MulOne B] [MulOne C],
      getE (@MonoidHom.comp A B C _ _ _)) := by
  eff_intro' A B C g f x
  eff_change getE (g (f x))
  eff

@[effect] theorem can_ringHom_toMonoidHom :
    Can (ALL (A : Type u) (B : Type v)
      [ERep A] [ERep B] [NonAssocSemiring A] [NonAssocSemiring B],
      INPUT f : A →+* B, getE f.toMonoidHom) := by
  eff_intro' A B (f,h)
  eff_apply h

@[effect low] theorem can_mulEquiv_coe :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B] [Mul A] [Mul B],
      INPUT f : A ≃* B, getE (⇑f)) := by
  eff_intro' A B (f,h)
  eff_apply h eff_fst

@[effect] theorem can_mulEquiv_symm :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B] [Mul A] [Mul B],
      INPUT f : A ≃* B, getE f.symm) := by
  eff_intro' A B (f,h)
  eff_split
  · eff_apply h eff_snd
  · eff_apply h eff_fst

/-! ## Units -/

@[effect] theorem can_units_val :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      getE (@Units.val A _)) := by
  eff_intro' A (x,h)
  eff_apply h eff_fst

@[effect] theorem can_units_invField :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      getE (@Units.inv A _)) := by
  eff_intro' A (x,h)
  eff_apply h eff_snd

@[effect] theorem can_units_mk :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      getE (@Units.mk A _)) := by
  eff_intro' A x y _ _
  eff_change getE (x, y)
  eff

@[effect] theorem can_units_mk0 :
    Can (ALL (A : Type u) [ERep A] [GroupWithZero A],
      getE (fun x : A => x⁻¹) ⟶ₑ getE (@Units.mk0 A _)) := by
  eff_expand Units.mk0
  eff

@[effect] theorem can_units_mkOfMulEqOne :
    Can (ALL (A : Type u) [ERep A] [Monoid A] [IsDedekindFiniteMonoid A],
      getE (@Units.mkOfMulEqOne A _ _)) := by
  eff_expand Units.mkOfMulEqOne
  eff

@[effect] theorem can_units_inv :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      getE (fun x : Aˣ => x⁻¹)) := by
  eff_intro' A x
  eff_change getE (x.inv, x.val)
  eff

@[effect] theorem can_units_one :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      getE (1 : A) ⟶ₑ getE (1 : Aˣ)) := by
  eff_intro' A
  eff_change getE ((1 : A), (1 : A))
  eff

@[effect] theorem can_units_mul :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      getE (fun x y : A => x * y) ⟶ₑ getE (fun x y : Aˣ => x * y)) := by
  eff_intro' A x y
  eff_change getE (x.val * y.val, y.inv * x.inv)
  eff

@[effect] theorem can_units_smul :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B] [Monoid A] [SMul A B],
      smulOps A B ⟶ₑ smulOps Aˣ B) := by
  eff_intro' A B x y
  eff_change getE (x.val • y)
  eff

@[effect] theorem can_units_decEq :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      decEqE A ⟶ₑ decEqE Aˣ) := by
  eff_intro' A x y
  rw [Units.ext_iff]
  eff

@[effect] theorem can_units_semiEq :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      semiEqE A ⟶ₑ semiEqE Aˣ) := by
  eff_intro' A x y
  rw [Units.ext_iff]
  eff

@[effect] theorem can_units_map :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B] [Monoid A] [Monoid B],
      getE (@Units.map A B _ _)) := by
  eff_intro' A B φ x
  eff_change getE (φ x.val, φ x.inv)
  eff

@[effect] theorem can_units_mapEquiv :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B] [Monoid A] [Monoid B],
      getE (@Units.mapEquiv A B _ _)) := by
  eff_intro' A B φ
  eff_split
  · eff_intro x
    eff_change getE (φ x.val, φ x.inv)
    eff
  · eff_intro y
    eff_change getE (φ.symm y.val, φ.symm y.inv)
    eff

@[effect] theorem can_units_enumerate :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      mulOps A ⟶ₑ semiEqE A ⟶ₑ enumerate A ⟶ₑ enumerate Aˣ) := by
  eff_intro' A
  eff_apply can_enum_surj {x : A × A // x.1 * x.2 = 1 ∧ x.2 * x.1 = 1} Aˣ
    (fun x => ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩)
    (fun x => ⟨⟨(x.val, x.inv), x.val_inv, x.inv_val⟩, rfl⟩)
  · eff
  · eff

@[effect] theorem can_units_listAll :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      mulOps A ⟶ₑ decEqE A ⟶ₑ listAll A ⟶ₑ listAll Aˣ) := by
  eff_intro' A
  eff_apply can_listAll_surj {x : A × A // x.1 * x.2 = 1 ∧ x.2 * x.1 = 1} Aˣ
    (fun x => ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩)
    (fun x => ⟨⟨(x.val, x.inv), x.val_inv, x.inv_val⟩, rfl⟩)
  · eff
  · eff

/-! ## Inverses

`Ring.inverse` is basic; used for matrix inversion and creating units.
Fallback via search if decidable unit predicate and enumerable carrier. -/

@[effect] theorem can_isUnit_group :
    Can (ALL (A : Type u) [ERep A] [GroupWithZero A],
      decEqE A ⟶ₑ getE (0 : A) ⟶ₑ getE (@IsUnit A _)) := by
  eff_intro' A x
  rw [isUnit_iff_ne_zero]
  eff

@[effect low] theorem can_isUnit_fin :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      finData A ⟶ₑ mulOps A ⟶ₑ getE (@IsUnit A _)) := by
  eff_intro' A x
  rw [isUnit_iff_exists]
  eff

@[effect] theorem can_isUnit_semi :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      enumerate A ⟶ₑ semiEqE A ⟶ₑ mulOps A ⟶ₑ getE (fun x : A => semi (IsUnit x))) := by
  eff_intro' A x
  rw [isUnit_iff_exists]
  eff

@[effect] theorem can_inverse_group :
    Can (ALL (A : Type u) [ERep A] [GroupWithZero A],
      getE (fun x : A => x⁻¹) ⟶ₑ getE (@Ring.inverse A _)) := by
  eff_intro' A x
  rw [Ring.inverse_eq_inv]
  eff

@[effect] theorem can_isUnit_unit :
    Can (ALL (A : Type u) [ERep A] [MonoidWithZero A],
      getE (@Ring.inverse A _) ⟶ₑ INPUT x : A, ALL h : IsUnit x, getE h.unit) := by
  eff_intro' A x h
  eff_change getE (x, (h.unit⁻¹).val)
  rw [← Ring.inverse_unit]
  eff_change getE (x, Ring.inverse x)
  eff

@[effect low] theorem can_isUnit_unit_search :
    Can (ALL (A : Type u) [ERep A] [Monoid A],
      enumerate A ⟶ₑ semiEqE A ⟶ₑ mulOps A ⟶ₑ
      INPUT x, ALL h : IsUnit (x : A), getE h.unit) := by
  eff_intro' A x h
  eff_search_eq fun y => y.val = x
  · exact fun y => by rw [Units.ext_iff, h.unit_spec]
  · eff
  · eff

@[effect low] theorem can_inverse_search :
    Can (ALL (A : Type u) [ERep A] [MonoidWithZero A],
      enumerate A ⟶ₑ semiEqE A ⟶ₑ mulOps A ⟶ₑ getE (0 : A) ⟶ₑ
      getE (@IsUnit A _) ⟶ₑ getE (@Ring.inverse A _)) := by
  eff_intro' A x
  eff_cases h : IsUnit x
  · eff
  · eff_via (h.unit⁻¹).val
    · eff
    · exact (Ring.inverse_unit h.unit).symm
  · rw [Ring.inverse_non_unit _ h]
    eff

@[effect] theorem can_matrix_isUnit :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      finData n ⟶ₑ ringOps R ⟶ₑ getE (@IsUnit R _) ⟶ₑ getE (@IsUnit (Matrix n n R) _)) := by
  eff_intro' n R A
  rw [isUnit_iff_isUnit_det]
  eff

@[effect] theorem can_matrix_inv :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      finData n ⟶ₑ ringOps R ⟶ₑ getE (@Ring.inverse R _) ⟶ₑ
      getE (fun A : Matrix n n R => A⁻¹)) := by
  eff_intro' n R A
  rw [Matrix.inv_def]
  eff

@[effect] theorem can_matrix_inverse :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      getE (fun A : Matrix n n R => A⁻¹) ⟶ₑ getE (@Ring.inverse (Matrix n n R) _)) := by
  eff_intro' n R A
  rw [← nonsing_inv_eq_ringInverse]
  eff

/-! ## GL -/

@[effect] theorem can_GL_map :
    Can (ALL (n : Type u) (R : Type v) (S : Type w)
      [ERep n] [ERep R] [ERep S] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S],
      getE (@GeneralLinearGroup.map n _ _ R _ S _)) := by
  eff_intro' n R S φ g
  eff_change getE (g.val.map φ, g.inv.map φ)
  eff

@[effect] theorem can_GL_det :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      finData n ⟶ₑ ringOps R ⟶ₑ getE (@GeneralLinearGroup.det n _ _ R _)) := by
  eff_intro' n R g
  eff_change getE (g.val.det, g.inv.det)
  eff

@[effect] theorem can_GL_scalar :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [Semiring R],
      decEqE n ⟶ₑ getE (0 : R) ⟶ₑ getE (@GeneralLinearGroup.scalar n _ _ R _)) := by
  eff_expand GeneralLinearGroup.scalar
  eff

@[effect] theorem can_GL_kronecker :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [Fintype m] [Fintype n] [DecidableEq
      m] [DecidableEq n] [CommSemiring R],
      getE (fun x y : R => x * y) ⟶ₑ
      getE (fun (x : GL m R) (y : GL n R) => GeneralLinearGroup.kronecker x y)) := by
  eff_expand GeneralLinearGroup.kronecker
  eff

theorem can_GL_of_val :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      getE (fun A : Matrix n n R => A⁻¹) ⟶ₑ
      ALL g : GL n R, getE g.val ⟶ₑ getE g) := by
  eff_intro' n R g
  eff_change getE (g.val, (g⁻¹).val)
  rw [GeneralLinearGroup.coe_inv]
  eff

@[effect] theorem can_GL_mk' :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      getE (fun A : Matrix n n R => A⁻¹) ⟶ₑ
      INPUT A : Matrix n n R, ALL h, getE (GeneralLinearGroup.mk' A h)) := by
  eff_intro' n R A h
  eff_apply can_GL_of_val
  · eff
  · eff_change getE A; eff

@[effect] theorem can_GL_mk'' :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      getE (fun A : Matrix n n R => A⁻¹) ⟶ₑ
      INPUT A : Matrix n n R, ALL h, getE (GeneralLinearGroup.mk'' A h)) := by
  eff_intro' n R A h
  eff_apply can_GL_of_val
  · eff
  · eff_change getE A; eff

@[effect] theorem can_GL_mkOfDetNeZero :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [Field R],
      getE (fun A : Matrix n n R => A⁻¹) ⟶ₑ
      INPUT A : Matrix n n R, ALL h, getE (GeneralLinearGroup.mkOfDetNeZero A h)) := by
  eff_intro' n R A h
  eff_apply can_GL_of_val
  · eff
  · eff_change getE A; eff

/-! ## Smoke tests -/

set_option synthInstance.maxSize 512 in
example : Can (ALL (n : Type) (R : Type) [Fintype n] [DecidableEq n]
    [ERep n] [ERep R] [Field R], finData n ⟶ₑ enumField R ⟶ₑ
    enumerate (GL n R) ∧ₑ mulOps (GL n R) ∧ₑ
    getE (fun (g : GL n R) => g.det.val) ∧ₑ
    getE (fun (g : GL n R) i => g i i) ∧ₑ
    getE (fun (A : Matrix n n R) => IsUnit A ∧ A⁻¹ = A)) := by
  eff

example : Can (ALL (R : Type) [Field R] [ERep R],
    enumField R ⟶ₑ INPUT n, ringOps (Matrix (Fin n) (Fin n) R) ∧ₑ
    getE (algebraMap R (Matrix (Fin n) (Fin n) R)) ∧ₑ
    getE (fun (g : GL (Fin n) R) => (g*g)⁻¹ ^ 3)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective
