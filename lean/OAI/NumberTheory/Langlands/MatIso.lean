module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.EquivFin

/-!
# Change of coordinates over the rationals

Rational matrices carrying two-sided inverses. `MatIso I J` sends vectors
indexed by I to vectors indexed by J (left action on columns).
The type needs only `Finite` instances; the constructor `ofInverse` takes
explicit matrix identities with any local `Fintype`s.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Rational matrix isomorphism. Entries have row = target index. -/
structure MatIso (I J : Type*) [Finite I] [Finite J] where
  mat : Matrix J I ℚ
  invMat : Matrix I J ℚ
  mat_inverse [Fintype I] [DecidableEq J] : mat * invMat = 1
  inverse_mat [Fintype J] [DecidableEq I] : invMat * mat = 1

namespace MatIso

variable {I J K L : Type*}

def ofInverse [fi : Fintype I] [fj : Fintype J] [di : DecidableEq I] [dj : DecidableEq J]
    (M : Matrix J I ℚ) (N : Matrix I J ℚ) (h : M * N = 1) (h' : N * M = 1) :
    MatIso I J where
  mat := M
  invMat := N
  mat_inverse := by
    intro f d
    rw [Subsingleton.elim f fi, Subsingleton.elim d dj]
    exact h
  inverse_mat := by
    intro f d
    rw [Subsingleton.elim f fj, Subsingleton.elim d di]
    exact h'

section Basic
variable [Finite I] [Finite J] [Finite K] [Finite L]

@[ext] theorem ext {f g : MatIso I J} (h : f.mat = g.mat) : f = g := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have i : f.invMat = g.invMat := by
    rw [← Matrix.mul_one f.invMat, ← g.mat_inverse, ← Matrix.mul_assoc, ← h,
      f.inverse_mat, Matrix.one_mul]
  cases f
  cases g
  congr

def symm (f : MatIso I J) : MatIso J I where
  mat := f.invMat
  invMat := f.mat
  mat_inverse := f.inverse_mat
  inverse_mat := f.mat_inverse

@[simp] theorem symm_symm (f : MatIso I J) : f.symm.symm = f := rfl

def refl (I : Type*) [Finite I] : MatIso I I := by
  classical
  letI := Fintype.ofFinite I
  exact .ofInverse 1 1 (Matrix.one_mul _) (Matrix.one_mul _)

@[simp] theorem symm_refl : (refl I).symm = refl I := rfl

theorem mat_refl [d : DecidableEq I] : (refl I).mat = 1 := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq I)]
  rfl

def trans (f : MatIso I J) (g : MatIso J K) : MatIso I K := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  apply ofInverse (g.mat * f.mat) (f.invMat * g.invMat)
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc f.mat, f.mat_inverse, Matrix.one_mul,
      g.mat_inverse]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.invMat, g.inverse_mat, Matrix.one_mul,
      f.inverse_mat]

@[simp] theorem symm_trans (f : MatIso I J) (g : MatIso J K) :
    (f.trans g).symm = g.symm.trans f.symm := rfl

end Basic

theorem mat_mul_mat_symm [Fintype I] [Finite J] [DecidableEq J] (f : MatIso I J) :
    f.mat * f.symm.mat = 1 := f.mat_inverse

theorem mat_symm_mul_mat [Finite I] [Fintype J] [DecidableEq I] (f : MatIso I J) :
    f.symm.mat * f.mat = 1 := f.inverse_mat

theorem mat_trans [Finite I] [d : Fintype J] [Finite K] (f : MatIso I J) (g : MatIso J K) :
    (f.trans g).mat = g.mat * f.mat := by
  conv_rhs => rw [Subsingleton.elim d (Fintype.ofFinite J)]
  rfl

section Group
variable [Finite I] [Finite J] [Finite K] [Finite L]

@[simp] theorem refl_trans (f : MatIso I J) : (refl I).trans f = f := by
  classical
  let := Fintype.ofFinite I
  apply ext
  rw [mat_trans, mat_refl, Matrix.mul_one]

@[simp] theorem trans_refl (f : MatIso I J) : f.trans (refl J) = f := by
  classical
  let := Fintype.ofFinite J
  apply ext
  rw [mat_trans, mat_refl, Matrix.one_mul]

@[simp] theorem trans_symm_cancel (f : MatIso I J) : f.trans f.symm = refl I := by
  classical
  let := Fintype.ofFinite J
  apply ext
  rw [mat_trans, mat_refl, mat_symm_mul_mat]

@[simp] theorem symm_trans_cancel (f : MatIso I J) : f.symm.trans f = refl J :=
  f.symm.trans_symm_cancel

theorem trans_assoc (f : MatIso I J) (g : MatIso J K) (h : MatIso K L) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  apply ext
  simp only [mat_trans, Matrix.mul_assoc]

instance : Group (MatIso I I) where
  mul f g := g.trans f
  mul_assoc f g h := (trans_assoc h g f).symm
  one := refl I
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := trans_symm_cancel

theorem one_def : (1 : MatIso I I) = refl I := rfl

theorem mul_def (f g : MatIso I I) : f * g = g.trans f := rfl

theorem inv_def (f : MatIso I I) : f⁻¹ = f.symm := rfl

theorem mat_one [DecidableEq I] : (1 : MatIso I I).mat = 1 := mat_refl

end Group

theorem mat_mul [Fintype I] (f g : MatIso I I) : (f * g).mat = f.mat * g.mat := mat_trans g f

variable [Finite I] [Finite J] [Finite K] [Finite L]

/-- Pull the indices back along two bijections. -/
def pull (f : MatIso I J) (e : K ≃ I) (d : L ≃ J) : MatIso K L := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  apply ofInverse (f.mat.submatrix d e) (f.invMat.submatrix e d)
  · rw [Matrix.submatrix_mul_equiv, f.mat_inverse, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, f.inverse_mat, Matrix.submatrix_one_equiv]

@[simp] theorem mat_pull (f : MatIso I J) (e : K ≃ I) (d : L ≃ J) :
    (f.pull e d).mat = f.mat.submatrix d e := rfl

@[simp] theorem symm_pull (f : MatIso I J) (e : K ≃ I) (d : L ≃ J) :
    (f.pull e d).symm = f.symm.pull d e := rfl

def ofEquiv (e : I ≃ J) : MatIso I J :=
  (refl J).pull e (Equiv.refl J)

theorem mat_ofEquiv_apply [DecidableEq J] (e : I ≃ J) (j : J) (i : I) :
    (ofEquiv e).mat j i = if j = e i then 1 else 0 := by
  rw [ofEquiv, mat_pull, mat_refl, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]

theorem mat_ofEquiv_apply' [DecidableEq I] (e : I ≃ J) (j : J) (i : I) :
    (ofEquiv e).mat j i = if e.symm j = i then 1 else 0 := by
  classical
  simp only [mat_ofEquiv_apply, Equiv.symm_apply_eq]

@[simp] theorem ofEquiv_refl : ofEquiv (Equiv.refl I) = refl I := by
  apply ext
  rfl

theorem ofEquiv_symm (e : I ≃ J) : ofEquiv e.symm = (ofEquiv e).symm := by
  classical
  ext i j
  rw [mat_ofEquiv_apply', Equiv.symm_symm, ofEquiv, symm_pull, symm_refl,
    mat_pull, mat_refl, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]

theorem mat_ofEquiv_trans (e : I ≃ J) (g : MatIso J K) :
    ((ofEquiv e).trans g).mat = g.mat.submatrix id e := by
  classical
  let := Fintype.ofFinite J
  ext k i
  rw [mat_trans, Matrix.mul_apply]
  simp only [mat_ofEquiv_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.submatrix_apply, id_eq]

theorem mat_trans_ofEquiv (f : MatIso I J) (e : J ≃ K) :
    (f.trans (ofEquiv e)).mat = f.mat.submatrix e.symm id := by
  classical
  let := Fintype.ofFinite J
  ext k i
  rw [mat_trans, Matrix.mul_apply]
  simp only [mat_ofEquiv_apply', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.submatrix_apply, id_eq]

theorem ofEquiv_trans (e : I ≃ J) (d : J ≃ K) :
    ofEquiv (e.trans d) = (ofEquiv e).trans (ofEquiv d) := by
  apply ext
  rw [mat_ofEquiv_trans]
  rfl

theorem pull_eq (f : MatIso I J) (e : K ≃ I) (d : L ≃ J) :
    f.pull e d = (ofEquiv e).trans (f.trans (ofEquiv d.symm)) := by
  apply ext
  rw [mat_ofEquiv_trans, mat_trans_ofEquiv]
  rfl

/-- Entries all integral. -/
def Integral (f : MatIso I J) : Prop := ∀ j i, ∃ a : ℤ, (a : ℚ) = f.mat j i

/-- Both matrix and inverse have integral entries. -/
def Unimod (f : MatIso I J) : Prop := f.Integral ∧ f.symm.Integral

end OAI.NumberTheory.Langlands.MatIso
