module

public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Matrices with sigma types

Direct sums of families of coordinate spaces; their inclusions/projections and
assembling matrices from block rows or columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MatrixApprox
open Function (Injective Surjective Bijective)

variable {ι : Type*} {m n : ι → Type*} {p q R : Type*}

/-- Assemble from block rows. -/
def blockRows (f : ∀ i, Matrix (m i) p R) : Matrix (Σ i, m i) p R :=
  of fun a => f a.1 a.2

/-- Assemble from block columns. -/
def blockCols (f : ∀ i, Matrix p (m i) R) : Matrix p (Σ i, m i) R :=
  of fun a b => f b.1 a b.2

@[simp]
lemma blockRows_apply (f : ∀ i, Matrix (m i) p R) (a b) :
    blockRows f a b = f a.1 a.2 b := rfl

@[simp]
lemma blockCols_apply (f : ∀ i, Matrix p (m i) R) (a b) :
    blockCols f a b = f b.1 a b.2 := rfl

section
variable (m R) [Zero R] [One R]

/-- Inclusion of one summand. -/
def blockIn (i : ι) : Matrix (Σ i, m i) (m i) R :=
  basisMap R (Sigma.mk i)

/-- Projection to one summand. -/
def blockOut (i : ι) : Matrix (m i) (Σ i, m i) R :=
  (blockIn m R i)ᵀ

lemma blockIn_transpose (i : ι) : (blockIn m R i)ᵀ = blockOut m R i := rfl

lemma blockOut_transpose (i : ι) : (blockOut m R i)ᵀ = blockIn m R i := rfl

end

variable [CommRing R] [Fintype ι] [∀ i, Fintype (m i)]

lemma blockOut_mul (A : Matrix (Σ i, m i) p R) (i : ι) :
    blockOut m R i * A = A.submatrix (Sigma.mk i) id :=
  basisMap_transpose_mul _ A

lemma mul_blockIn (A : Matrix p (Σ i, m i) R) (i : ι) :
    A * blockIn m R i = A.submatrix id (Sigma.mk i) :=
  mul_basisMap A _

section
variable (m R)

@[simp]
lemma blockOut_blockIn (i : ι) [DecidableEq (m i)] :
    blockOut m R i * blockIn m R i = 1 :=
  basisMap_left_inv (by intro _ _ h; injection h)

lemma blockOut_blockIn_ne {i j : ι} (h : i ≠ j) :
    blockOut m R i * blockIn m R j = 0 := by
  classical
  rw [blockOut_mul, blockIn]
  ext a b
  rw [submatrix_apply, basisMap_apply, ite_eq_right (fun he => h (congrArg Sigma.fst he))]
  rfl

lemma minj_blockIn (i : ι) : Injective (blockIn m R i).mulVec := by
  classical
  exact minj_of_mul (A := blockOut m R i) (by rw [blockOut_blockIn]; exact minj_one)

lemma msurj_blockOut (i : ι) : Surjective (blockOut m R i).mulVec := by
  classical
  exact msurj_of_mul (B := blockIn m R i) (by rw [blockOut_blockIn]; exact msurj_one)

end

lemma blockOut_mulVec (v : (Σ i, m i) → R) (i : ι) :
    blockOut m R i *ᵥ v = v ∘ Sigma.mk i :=
  basisMap_transpose_mulVec _ v

lemma blockOut_ext_vec {x y : (Σ i, m i) → R}
    (h : ∀ i, blockOut m R i *ᵥ x = blockOut m R i *ᵥ y) :
    x = y := by
  simp only [blockOut_mulVec] at h
  exact funext fun a => congrFun (h a.1) a.2

@[simp]
lemma blockOut_blockRows (f : ∀ i, Matrix (m i) p R) (i : ι) :
    blockOut m R i * blockRows f = f i :=
  blockOut_mul _ i

@[simp]
lemma blockCols_blockIn (f : ∀ i, Matrix p (m i) R) (i : ι) :
    blockCols f * blockIn m R i = f i :=
  mul_blockIn _ i

lemma blockRows_blockOut_mul (A : Matrix (Σ i, m i) p R) :
    blockRows (fun i => blockOut m R i * A) = A := by
  simp only [blockOut_mul]
  rfl

lemma blockCols_mul_blockIn (A : Matrix p (Σ i, m i) R) :
    blockCols (fun i => A * blockIn m R i) = A := by
  simp only [mul_blockIn]
  rfl

lemma blockOut_ext {A B : Matrix (Σ i, m i) p R}
    (h : ∀ i, blockOut m R i * A = blockOut m R i * B) :
    A = B := by
  rw [← blockRows_blockOut_mul A, funext h, blockRows_blockOut_mul]

lemma blockIn_ext {A B : Matrix p (Σ i, m i) R}
    (h : ∀ i, A * blockIn m R i = B * blockIn m R i) :
    A = B := by
  rw [← blockCols_mul_blockIn A, funext h, blockCols_mul_blockIn]

variable (m R) in
lemma sum_blockIn_blockOut [DecidableEq (Σ i, m i)] :
    ∑ i, blockIn m R i * blockOut m R i = 1 := by
  classical
  apply blockOut_ext
  intro i
  rw [Matrix.mul_sum, Matrix.mul_one, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_assoc, blockOut_blockIn, Matrix.one_mul]
  · intro j _ h
    rw [← Matrix.mul_assoc, blockOut_blockIn_ne m R h.symm, Matrix.zero_mul]

lemma sum_blockIn_mul (A : Matrix (Σ i, m i) p R) :
    ∑ i, blockIn m R i * (blockOut m R i * A) = A := by
  classical
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, sum_blockIn_blockOut, Matrix.one_mul]

lemma sum_mul_blockOut (A : Matrix p (Σ i, m i) R) :
    ∑ i, (A * blockIn m R i) * blockOut m R i = A := by
  classical
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, sum_blockIn_blockOut, Matrix.mul_one]

lemma sum_blockIn_mulVec (v : (Σ i, m i) → R) :
    ∑ i, blockIn m R i *ᵥ blockOut m R i *ᵥ v = v := by
  classical
  simp only [mulVec_mulVec, ← sum_mulVec, sum_blockIn_blockOut, one_mulVec]

lemma sum_mul_block_mul (A : Matrix p (Σ i, m i) R) (B : Matrix (Σ i, m i) q R) :
    ∑ i, (A * blockIn m R i) * (blockOut m R i * B) = A * B := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, sum_blockIn_mul]

lemma blockCols_mul_blockRows (f : ∀ i, Matrix p (m i) R) (g : ∀ i, Matrix (m i) q R) :
    blockCols f * blockRows g = ∑ i, f i * g i := by
  rw [← sum_mul_block_mul]
  simp only [blockCols_blockIn, blockOut_blockRows]

lemma blockRows_eq_sum (f : ∀ i, Matrix (m i) p R) :
    blockRows f = ∑ i, blockIn m R i * f i := by
  rw [← sum_blockIn_mul (blockRows f)]
  simp only [blockOut_blockRows]

lemma blockCols_eq_sum (f : ∀ i, Matrix p (m i) R) :
    blockCols f = ∑ i, f i * blockOut m R i := by
  rw [← sum_mul_blockOut (blockCols f)]
  simp only [blockCols_blockIn]

lemma block_range (A : Matrix p (Σ i, m i) R) :
    A.mulVecLin.range = ⨆ i, (A * blockIn m R i).mulVecLin.range := by
  apply le_antisymm _ (iSup_le fun i => mat_range_mul_le _ _)
  rintro _ ⟨v, rfl⟩
  rw [← sum_blockIn_mulVec v, map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  exact ⟨_, (mulVec_mulVec ..).symm⟩

lemma block_ker [Fintype p] (A : Matrix (Σ i, m i) p R) :
    A.mulVecLin.ker = ⨅ i, (blockOut m R i * A).mulVecLin.ker := by
  apply le_antisymm (le_iInf fun i => mat_le_ker_mul _ _)
  intro v hv
  apply blockOut_ext_vec
  intro i
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_zero]
  exact (Submodule.mem_iInf _).mp hv i

lemma blockCols_range (f : ∀ i, Matrix p (m i) R) :
    (blockCols f).mulVecLin.range = ⨆ i, (f i).mulVecLin.range := by
  rw [block_range]
  simp only [blockCols_blockIn]

lemma blockRows_ker [Fintype p] (f : ∀ i, Matrix (m i) p R) :
    (blockRows f).mulVecLin.ker = ⨅ i, (f i).mulVecLin.ker := by
  rw [block_ker]
  simp only [blockOut_blockRows]

/-! ## Block-diagonal -/

variable [DecidableEq ι] [∀ i, Fintype (n i)]
variable (f : ∀ i, Matrix (n i) (m i) R)

lemma blockDiagonal'_blockIn (i : ι) :
    blockDiagonal' f * blockIn m R i = blockIn n R i * f i := by
  classical
  apply blockOut_ext
  intro j
  rw [← Matrix.mul_assoc (blockOut n R j) (blockIn n R i), mul_blockIn, blockOut_mul]
  by_cases h : j = i
  · subst j
    rw [blockOut_blockIn, Matrix.one_mul]
    exact Matrix.ext (blockDiagonal'_apply_eq f i)
  · rw [blockOut_blockIn_ne n R h, Matrix.zero_mul]
    exact Matrix.ext (fun a b => blockDiagonal'_apply_ne f a b h)

lemma blockOut_blockDiagonal' (i : ι) :
    blockOut n R i * blockDiagonal' f = f i * blockOut m R i := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, blockDiagonal'_transpose,
    blockOut_transpose, blockOut_transpose, blockDiagonal'_blockIn]

lemma blockOut_blockDiagonal'_mulVec (v : (Σ i, m i) → R) (i : ι) :
    blockOut n R i *ᵥ blockDiagonal' f *ᵥ v =
      f i *ᵥ blockOut m R i *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, blockOut_blockDiagonal']

lemma blockDiagonal'_mulVec (v : (Σ i, m i) → R) (i : ι) (a : n i) :
    (blockDiagonal' f *ᵥ v) ⟨i, a⟩ =
      (f i *ᵥ (v ∘ Sigma.mk i)) a := by
  have h := blockOut_blockDiagonal'_mulVec f v i
  rw [blockOut_mulVec, blockOut_mulVec] at h
  exact congrFun h a

variable {f}

lemma minj_blockDiagonal' (h : ∀ i, Injective (f i).mulVec) :
    Injective (blockDiagonal' f).mulVec := by
  intro v w e
  apply blockOut_ext_vec
  intro i
  apply h
  rw [← blockOut_blockDiagonal'_mulVec, ← blockOut_blockDiagonal'_mulVec, e]

lemma msurj_blockDiagonal' (h : ∀ i, Surjective (f i).mulVec) :
    Surjective (blockDiagonal' f).mulVec := by
  intro v
  choose w hw using (fun i => h i (v ∘ Sigma.mk i))
  refine ⟨fun a => w a.1 a.2, ?_⟩
  funext ⟨i, a⟩
  rw [blockDiagonal'_mulVec]
  exact congrFun (hw i) a

lemma mbij_blockDiagonal' (h : ∀ i, Bijective (f i).mulVec) :
    Bijective (blockDiagonal' f).mulVec :=
  ⟨minj_blockDiagonal' (fun i => (h i).1), msurj_blockDiagonal' (fun i => (h i).2)⟩

end OAI.NumberTheory.Transcendence.Groups
