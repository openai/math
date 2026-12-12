module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Reading rational matrices over test rings

If a complex matrix `A` is rational over `F`, `matOver F R A` reads it in any
`F`-algebra `R`. It is defined even without rationality, using an arbitrary
`F`-linear splitting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Function (Injective Surjective Exact)
open Matrix
open scoped Kronecker

variable (F : Type) [Field F] [Algebra F ℂ]
variable (R : Type*) [CommRing R] [Algebra F R]


/-- An arbitrary linear splitting. -/
def scalarRewind : ℂ →ₗ[F] F :=
  ((Algebra.linearMap F ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F ℂ).injective)).choose

@[simp]
lemma scalarRewind_algebraMap (x : F) : scalarRewind F (algebraMap F ℂ x) = x :=
  LinearMap.congr_fun ((Algebra.linearMap F ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F ℂ).injective)).choose_spec x

/-- Read an `F`-rational scalar over `R`. -/
def scalarOver : ℂ →ₗ[F] R :=
  (Algebra.linearMap F R).comp (scalarRewind F)

@[simp]
lemma scalarOver_algebraMap (x : F) : scalarOver F R (algebraMap F ℂ x) = algebraMap F R x := by
  simp [scalarOver]

@[simp]
lemma scalarOver_one : scalarOver F R 1 = 1 := by
  simpa using scalarOver_algebraMap F R 1

lemma scalarOver_mul {x y : ℂ} (hx : IsRationalPoint F x) :
    scalarOver F R (x * y) = scalarOver F R x * scalarOver F R y := by
  obtain ⟨x, rfl⟩ := isRationalPoint_iff.mp hx
  rw [scalarOver_algebraMap, ← Algebra.smul_def, map_smul, Algebra.smul_def]

lemma scalarOver_mul' {x y : ℂ} (hy : IsRationalPoint F y) :
    scalarOver F R (x * y) = scalarOver F R x * scalarOver F R y := by
  rw [mul_comm, scalarOver_mul F R hy, mul_comm]

variable {l m n p : Type}

/-- Read an `F`-rational matrix over `R`. -/
def matOver : Matrix m n ℂ →ₗ[F] Matrix m n R :=
  (scalarOver F R).mapMatrix

lemma matOver_apply (A : Matrix m n ℂ) (i j) :
    matOver F R A i j = scalarOver F R (A i j) := rfl

lemma matOver_map (A : Matrix m n F) :
    matOver F R (A.map (algebraMap F ℂ)) = A.map (algebraMap F R) :=
  Matrix.ext fun _ _ => scalarOver_algebraMap F R _

@[simp]
lemma matOver_one [DecidableEq n] :
    matOver F R (1 : Matrix n n ℂ) = 1 := by
  ext
  simp [matOver_apply, Matrix.one_apply, apply_ite (scalarOver F R)]

@[simp]
lemma matOver_transpose (A : Matrix m n ℂ) :
    matOver F R Aᵀ = (matOver F R A)ᵀ := rfl

@[simp]
lemma matOver_basisMap (f : n → m) :
    matOver F R (MatrixApprox.basisMap ℂ f) = MatrixApprox.basisMap R f := by
  classical
  ext
  simp [matOver_apply, MatrixApprox.basisMap_apply, apply_ite (scalarOver F R)]

lemma matOver_self {A : Matrix m n ℂ} (h : IsRationalPoint F A) : matOver F ℂ A = A := by
  obtain ⟨A, rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  exact matOver_map F ℂ A

lemma matOver_mul [Fintype m] {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    (h : IsRationalPoint F A) :
    matOver F R (A * B) = matOver F R A * matOver F R B := by
  ext
  simp only [matOver_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => scalarOver_mul F R (isRationalPoint_matrix_iff.mp h _ _)

lemma matOver_mul' [Fintype m] {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    (h : IsRationalPoint F B) :
    matOver F R (A * B) = matOver F R A * matOver F R B := by
  ext
  simp only [matOver_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => scalarOver_mul' F R (isRationalPoint_matrix_iff.mp h _ _)

lemma matOver_kronecker {A : Matrix l m ℂ} {B : Matrix n p ℂ} (h : IsRationalPoint F A) :
    matOver F R (A ⊗ₖ B) = matOver F R A ⊗ₖ matOver F R B :=
  Matrix.ext fun _ _ => scalarOver_mul F R (isRationalPoint_matrix_iff.mp h _ _)

variable {R} {S : Type*} [CommRing S] [Algebra F S]

lemma map_matOver (φ : R →ₐ[F] S) (A : Matrix m n ℂ) :
    (matOver F R A).map φ = matOver F S A :=
  Matrix.ext fun _ _ => φ.commutes _

variable (R)

lemma algebraMap_matOver (A : Matrix m n ℂ) :
    (matOver F F A).map (algebraMap F R) = matOver F R A :=
  map_matOver F (Algebra.ofId F R) A

lemma matOver_inj [Nontrivial R] {A B : Matrix m n ℂ}
    (hA : IsRationalPoint F A) (hB : IsRationalPoint F B) :
    matOver F R A = matOver F R B ↔ A = B := by
  obtain ⟨A, rfl⟩ := isRationalPoint_matrix_iff_range.mp hA
  obtain ⟨B, rfl⟩ := isRationalPoint_matrix_iff_range.mp hB
  rw [matOver_map, matOver_map,
    (Matrix.map_injective (algebraMap F R).injective).eq_iff,
    (Matrix.map_injective (algebraMap F ℂ).injective).eq_iff]

lemma matOver_extension (L : Type) [Field L] [Algebra F L] [Algebra L ℂ]
    [Algebra L R] [IsScalarTower F L ℂ] [IsScalarTower F L R]
    {A : Matrix m n ℂ} (h : IsRationalPoint F A) :
    matOver L R A = matOver F R A := by
  obtain ⟨A, rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  rw [matOver_map]
  ext
  rw [matOver_apply, map_apply, map_apply, IsScalarTower.algebraMap_apply F L ℂ,
    scalarOver_algebraMap, ← IsScalarTower.algebraMap_apply]

variable [Fintype m] [Fintype n] [Fintype l] {A : Matrix m n ℂ}

lemma matOver_minj (h : IsRationalPoint F A) (ha : Injective A.mulVec) :
    Injective (matOver F R A).mulVec := by
  classical
  obtain ⟨B, -, hB⟩ := h.exists_leftInverse ha
  exact minj_of_leftInverse (C := matOver F R B) (by
    rw [← matOver_mul' F R h, hB, matOver_one])

lemma matOver_msurj (h : IsRationalPoint F A) (ha : Surjective A.mulVec) :
    Surjective (matOver F R A).mulVec := by
  classical
  obtain ⟨B, -, hB⟩ := h.exists_rightInverse ha
  exact msurj_of_rightInverse (C := matOver F R B) (by
    rw [← matOver_mul F R h, hB, matOver_one])

lemma matOver_exact_of_minj {B : Matrix l m ℂ}
    (hA : IsRationalPoint F A) (hB : IsRationalPoint F B)
    (ha : Injective A.mulVec) (h : Exact A.mulVec B.mulVec) :
    Exact (matOver F R A).mulVec (matOver F R B).mulVec := by
  classical
  obtain ⟨U, -, hu⟩ := hA.exists_leftInverse ha
  have hk : B.mulVecLin.ker ≤ (1 - A * U).mulVecLin.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := (h x).mp hx
    change (1 - A * U) *ᵥ (A *ᵥ y) = 0
    rw [mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc, hu, Matrix.mul_one,
      Matrix.one_mul, sub_self, zero_mulVec]
  obtain ⟨V, hv⟩ := mat_ker_le_iff_exists_mul.mp hk
  have hv := congrArg (matOver F R) hv
  rw [matOver_mul' F R hB, map_sub, matOver_one, matOver_mul F R hA,
    eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at hv
  intro x
  constructor
  · intro hx
    exact ⟨matOver F R U *ᵥ x, by
      rw [mulVec_mulVec, hv, sub_mulVec, ← mulVec_mulVec, hx, mulVec_zero, one_mulVec, sub_zero]⟩
  · rintro ⟨y, rfl⟩
    rw [mulVec_mulVec, ← matOver_mul F R hB, mat_exact_mul h, map_zero, zero_mulVec]

end OAI.NumberTheory.Transcendence.Groups
