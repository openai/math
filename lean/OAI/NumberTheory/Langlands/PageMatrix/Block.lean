module

public import Mathlib.Data.Matrix.Basic

/-!
# Matrix conveniences for pages

If an axis set injects in a larger one, `inc`, `prj` are the inclusion
and projection matrices. `paste i j x` places the rectangular matrix `x`
at row positions `i` and column positions `j`.

Used for assembling columns with multiple blocks of outputs, embedding
matrices between sectors into the ambient endomorphism ring, etc.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PageMatrix

variable {A B C D I J K R : Type*} [Semiring R] [DecidableEq I]

/-- Disjoint axis positions. -/
def Apart (i : A ↪ I) (j : B ↪ I) : Prop := ∀ a b, i a ≠ j b

omit [DecidableEq I] in
theorem Apart.symm {i : A ↪ I} {j : B ↪ I} (h : Apart i j) : Apart j i :=
  fun b a => (h a b).symm

/-- The matrix of inclusion along an axis injection. -/
def inc (i : A ↪ I) : Matrix I A R := (1 : Matrix I I R).submatrix id i

/-- The matrix of projection along an axis injection. -/
def prj (i : A ↪ I) : Matrix A I R := (1 : Matrix I I R).submatrix i id

@[simp]
theorem inc_refl : inc (.refl I) = (1 : Matrix I I R) := rfl

@[simp]
theorem prj_refl : prj (.refl I) = (1 : Matrix I I R) := rfl

section
variable [Fintype I]

theorem mul_inc (x : Matrix B I R) (i : A ↪ I) : x * inc i = x.submatrix id i :=
  Matrix.mul_submatrix_one (.refl I) i x

theorem prj_mul (i : A ↪ I) (x : Matrix I B R) : prj i * x = x.submatrix i id :=
  Matrix.one_submatrix_mul i (.refl I) x

@[simp]
theorem prj_inc [DecidableEq A] (i : A ↪ I) :
    prj i * inc i = (1 : Matrix A A R) := by
  rw [mul_inc]
  exact Matrix.submatrix_one_embedding i

theorem Apart.prj_inc {i : A ↪ I} {j : B ↪ I} (h : Apart i j) :
    prj i * inc j = (0 : Matrix A B R) := by
  rw [mul_inc]
  exact Matrix.ext fun a b => Matrix.one_apply_ne (h a b)

variable [DecidableEq J]

theorem inc_mul_inc (j : I ↪ J) (i : A ↪ I) :
    inc j * inc i = (inc (i.trans j) : Matrix J A R) := mul_inc _ _

theorem prj_mul_prj (i : A ↪ I) (j : I ↪ J) :
    prj i * prj j = (prj (i.trans j) : Matrix A J R) := prj_mul _ _

end

variable [DecidableEq J] [Fintype A] [Fintype B]

/-- Place a rectangular matrix into given row and column positions. -/
def paste (i : A ↪ I) (j : B ↪ J) (x : Matrix A B R) : Matrix I J R :=
  inc i * x * prj j

@[simp]
theorem paste_zero (i : A ↪ I) (j : B ↪ J) : paste i j (0 : Matrix A B R) = 0 := by
  simp [paste]

theorem paste_add (i : A ↪ I) (j : B ↪ J) (x y : Matrix A B R) :
    paste i j (x + y) = paste i j x + paste i j y := by
  simp only [paste, Matrix.mul_add, Matrix.add_mul]

theorem paste_sum (i : A ↪ I) (j : B ↪ J) (s : Finset K) (x : K → Matrix A B R) :
    paste i j (∑ k ∈ s, x k) = ∑ k ∈ s, paste i j (x k) := by
  simp only [paste, Matrix.mul_sum, Matrix.sum_mul]

@[simp]
theorem paste_refl [DecidableEq A] [DecidableEq B] (x : Matrix A B R) :
    paste (.refl A) (.refl B) x = x := by
  simp [paste]

theorem paste_paste {L : Type*} [DecidableEq K] [DecidableEq L] [Fintype I] [Fintype J]
    (i : A ↪ I) (j : B ↪ J) (i' : I ↪ K) (j' : J ↪ L) (x : Matrix A B R) :
    paste i' j' (paste i j x) = paste (i.trans i') (j.trans j') x := by
  simp only [paste, ← inc_mul_inc, ← prj_mul_prj, Matrix.mul_assoc]

@[simp]
theorem paste_inc [Fintype J] (i : A ↪ I) (j : B ↪ J) (x : Matrix A B R) :
    paste i j x * inc j = inc i * x := by
  classical
  rw [paste, Matrix.mul_assoc, prj_inc, Matrix.mul_one]

theorem Apart.paste_inc [Fintype J] {j : B ↪ J} {k : C ↪ J} (h : Apart j k) (i : A ↪ I)
    (x : Matrix A B R) : paste i j x * inc k = (0 : Matrix I C R) := by
  rw [paste, Matrix.mul_assoc, h.prj_inc, Matrix.mul_zero]

@[simp]
theorem prj_paste [Fintype I] (i : A ↪ I) (j : B ↪ J) (x : Matrix A B R) :
    prj i * paste i j x = x * prj j := by
  classical
  rw [paste, ← Matrix.mul_assoc, ← Matrix.mul_assoc, prj_inc, Matrix.one_mul]

theorem Apart.prj_paste [Fintype I] {k : C ↪ I} {i : A ↪ I} (h : Apart k i) (j : B ↪ J)
    (x : Matrix A B R) : prj k * paste i j x = (0 : Matrix C J R) := by
  rw [paste, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.prj_inc, Matrix.zero_mul, Matrix.zero_mul]

section
variable [Fintype J] [Fintype C] [DecidableEq K]

@[simp]
theorem paste_mul (i : A ↪ I) (j : B ↪ J) (k : C ↪ K)
    (x : Matrix A B R) (y : Matrix B C R) :
    paste i j x * paste j k y = paste i k (x * y) := by
  rw [paste.eq_1 j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, paste_inc, Matrix.mul_assoc (inc i)]
  rfl

theorem Apart.paste_mul [Fintype D] {j : B ↪ J} {j' : D ↪ J} (h : Apart j j')
    (i : A ↪ I) (k : C ↪ K) (x : Matrix A B R) (y : Matrix D C R) :
    paste i j x * paste j' k y = 0 := by
  rw [paste.eq_1 j', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.paste_inc, Matrix.zero_mul,
    Matrix.zero_mul]

end

section ring
variable {T : Type*} [Ring T]

theorem paste_neg (i : A ↪ I) (j : B ↪ J) (x : Matrix A B T) :
    paste i j (-x) = -paste i j x := by
  simp [paste]

theorem paste_sub (i : A ↪ I) (j : B ↪ J) (x y : Matrix A B T) :
    paste i j (x - y) = paste i j x - paste i j y := by
  simp only [sub_eq_add_neg, paste_add, paste_neg]

end ring

section map
variable {S : Type*} [Semiring S]

omit [Fintype A] in
theorem map_inc (f : R →+* S) (i : A ↪ I) : (inc i).map f = inc i := by
  simp only [inc, ← Matrix.submatrix_map, Matrix.map_one, map_zero, map_one]

omit [Fintype A] in
theorem map_prj (f : R →+* S) (i : A ↪ I) : (prj i).map f = prj i := by
  simp only [prj, ← Matrix.submatrix_map, Matrix.map_one, map_zero, map_one]

theorem map_paste (f : R →+* S) (i : A ↪ I) (j : B ↪ J) (x : Matrix A B R) :
    (paste i j x).map f = paste i j (x.map f) := by
  simp only [paste, Matrix.map_mul, map_inc, map_prj]

end map
end OAI.NumberTheory.Langlands.PageMatrix
