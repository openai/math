module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
public import OAI.NumberTheory.Transcendence.MatrixApprox.Chain

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

namespace Coord

section

variable [Semiring K]

@[simps]
def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..

@[ext]
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩

variable (G : Coord m n K)

@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl

theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl

theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl

theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl

theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)

variable (K) in
/-- Coordinate change attached to a bijection; sends basis vector
`i` to basis vector `e i`. -/
@[simps]
def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp

variable (K m) in
def refl : Coord m m K := perm K (.refl _)

@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl

theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)

@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl

@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]

@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]

@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]

@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm

variable (H : Coord p q K)

theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]

@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]

@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]

@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A

theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp

theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]

theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]

theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl

@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]

theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]

theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]

@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]

theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]

theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]

variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

@[simps]
def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp

theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl

end

theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm

theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]

section

variable [CommSemiring K]

def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])

theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl

/-- Identification with linear equivalences. -/
def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v

theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm

theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]

@[simps (rhsMd := .default)]
def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])

theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]

theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm

@[simps]
def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]

theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl

end

section

variable [Semiring K]

@[simps (rhsMd := .default)]
def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul

def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩

variable [DecidableEq ι] [Fintype ι]

@[simps (rhsMd := .default)]
def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl

variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]

@[simps (rhsMd := .default)]
def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl

end

section

variable [Field K]

def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)

@[simps (rhsMd := .default)]
def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])

theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]

theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end

section

variable [Fintype ι] [DecidableEq ι]

theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl

theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)

theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))

end

end Coord

omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm

omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl

namespace Coord

section

variable [Semiring K]

@[simps (rhsMd := .default)]
def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])

theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl

end

end Coord

variable {a b c d : ℝ}

theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)

namespace Coord

variable {G : Coord m n K}

theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩

theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩

theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩

theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩

theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩

theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩

theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩

theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)

theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩

variable [DecidableEq ι] [Fintype ι]

theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩

theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩

end Coord

variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}

theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2

theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2


end OAI.NumberTheory.Transcendence.MatrixApprox
