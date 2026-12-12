module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Base change of integer vectors and matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

variable (R : Type*) [CommRing R] {m n p : Type*}

/-- Integer vector, cast to R. -/
def iv (v : n → ℤ) : n → R := fun i => v i

/-- Integer matrix, cast to R. -/
def ix (A : Matrix m n ℤ) : Matrix m n R := A.map Int.cast

lemma iv_apply (v : n → ℤ) (i : n) : iv R v i = v i := rfl
lemma ix_apply (A : Matrix m n ℤ) (i : m) (j : n) : ix R A i j = A i j := rfl

@[simp] lemma iv_zero : iv R (0 : n → ℤ) = 0 := by ext; simp [iv]
@[simp] lemma ix_zero : ix R (0 : Matrix m n ℤ) = 0 := by ext; simp [ix]

lemma iv_injective [CharZero R] : Function.Injective (iv R (n := n)) := by
  intro v w h
  exact funext fun i => Int.cast_injective (α := R) (congrFun h i)

lemma ix_injective [CharZero R] : Function.Injective (ix R (m := m) (n := n)) := by
  intro A B h
  ext i j
  exact Int.cast_injective (α := R) (congrArg (fun M => M i j) h)

@[simp] lemma iv_eq_zero [CharZero R] (v : n → ℤ) : iv R v = 0 ↔ v = 0 :=
  iv_zero (n := n) R ▸ (iv_injective R).eq_iff

lemma iv_add (v w : n → ℤ) : iv R (v + w) = iv R v + iv R w := by ext; simp [iv]
lemma iv_neg (v : n → ℤ) : iv R (-v) = -iv R v := by ext; simp [iv]
lemma iv_sub (v w : n → ℤ) : iv R (v - w) = iv R v - iv R w := by ext; simp [iv]
lemma iv_zsmul (a : ℤ) (v : n → ℤ) : iv R (a • v) = (a : R) • iv R v := by ext; simp [iv]
lemma iv_single [DecidableEq n] (i : n) (a : ℤ) :
    iv R (Pi.single i a) = Pi.single i a := by ext; simp [iv, Pi.single_apply]

lemma ix_add (A B : Matrix m n ℤ) : ix R (A + B) = ix R A + ix R B := by ext; simp [ix]
lemma ix_neg (A : Matrix m n ℤ) : ix R (-A) = -ix R A := by ext; simp [ix]
lemma ix_sub (A B : Matrix m n ℤ) : ix R (A - B) = ix R A - ix R B := by ext; simp [ix]
lemma ix_zsmul (a : ℤ) (A : Matrix m n ℤ) : ix R (a • A) = (a : R) • ix R A := by ext; simp [ix]
lemma ix_transpose (A : Matrix m n ℤ) : ix R Aᵀ = (ix R A)ᵀ := rfl

lemma iv_elim (v : m → ℤ) (w : n → ℤ) :
    iv R (Sum.elim v w) = Sum.elim (iv R v) (iv R w) := by
  ext (i | i) <;> rfl

@[simp] lemma ix_one [DecidableEq n] : ix R (1 : Matrix n n ℤ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

variable [Fintype n]

lemma ix_mul (A : Matrix m n ℤ) (B : Matrix n p ℤ) : ix R (A * B) = ix R A * ix R B :=
  Matrix.map_mul (f := Int.castRingHom R)

lemma iv_mulVec (A : Matrix m n ℤ) (v : n → ℤ) : iv R (A *ᵥ v) = ix R A *ᵥ iv R v :=
  funext ((Int.castRingHom R).map_mulVec A v)

lemma iv_dot (v w : n → ℤ) : iv R v ⬝ᵥ iv R w = (v ⬝ᵥ w : ℤ) := by
  simp [dotProduct, iv]

variable [DecidableEq n]

lemma det_ix (A : Matrix n n ℤ) : (ix R A).det = A.det :=
  ((Int.castRingHom R).map_det A).symm

lemma ix_unit {A : Matrix n n ℤ} (h : IsUnit A) : IsUnit (ix R A) :=
  h.map (Int.castRingHom R).mapMatrix

lemma det_ix_unit {A : Matrix n n ℤ} (h : IsUnit A) :
    (ix R A).det = 1 ∨ (ix R A).det = -1 := by
  rw [det_ix]
  rcases Int.isUnit_iff.mp ((isUnit_iff_isUnit_det A).mp h) with h' | h' <;> simp [h']

lemma det_ix_sq {A : Matrix n n ℤ} (h : IsUnit A) : (ix R A).det ^ 2 = 1 := by
  rcases det_ix_unit R h with h' | h' <;> simp [h']

lemma det_ix_pull {U : Matrix n n ℤ} (h : IsUnit U) (A : Matrix n n R) :
    ((ix R U)ᵀ * A * ix R U).det = A.det := by
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← sq, det_ix_sq _ h, one_mul]

end OAI.NumberTheory.Transcendence.Exponential.Siegel
