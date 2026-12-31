module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs

/-!
# Basic matrix constructions

Diagonals, root elements, Weyl elements (acting on column vectors by permuting the basis),
transpose, contragredient, and the last row and its stabilizer.
-/

@[expose] public section

open scoped Matrix

namespace OAI.NumberTheory.Langlands.MGL

noncomputable section

variable {n : ℕ} {R : Type} [CommRing R]

/-- Diagonal subgroup. -/
def diag : (Fin n → Rˣ) →* MGL n R :=
  MonoidHom.toHomUnits {
    toFun a := Matrix.diagonal fun i => (a i).val
    map_one' := Matrix.diagonal_one
    map_mul' _ _ := (Matrix.diagonal_mul_diagonal _ _).symm
  }

@[simp]
lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = Matrix.diagonal fun i => (a i).val := rfl

section Root

variable {i j : Fin n} (h : i ≠ j) (x y : R)

/-- Standard root element `1 + x Eᵢⱼ`. -/
def root {i j : Fin n} (h : i ≠ j) (x : R) : MGL n R where
  val := Matrix.transvection i j x
  inv := Matrix.transvection i j (-x)
  val_inv := by rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same i j h, neg_add_cancel,
    Matrix.transvection_zero]

@[simp]
lemma val_root : (root h x).val = Matrix.transvection i j x := rfl

@[simp]
lemma root_zero : root h (0 : R) = 1 := Units.ext (Matrix.transvection_zero i j)

lemma root_neg : root h (-x) = (root h x)⁻¹ := Units.ext rfl


lemma root_add : root h (x + y) = root h x * root h y :=
  Units.ext (Matrix.transvection_mul_transvection_same i j h x y).symm

end Root

set_option backward.isDefEq.respectTransparency.types false in
/-- Permutation matrices as a homomorphism. The pair `(w j,j)` has entry `1`. -/
def weyl (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* MGL n R :=
  MonoidHom.toHomUnits {
    toFun w := Matrix.of fun i j => if i = w j then 1 else 0
    map_one' := by ext; simp [Matrix.one_apply]
    map_mul' _ _ := by ext; simp [Matrix.mul_apply]
  }

lemma weyl_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (weyl R w).val i j = if i = w j then 1 else 0 := rfl

/-- The long Weyl permutation matrix. -/
def long (n : ℕ) (R : Type) [CommRing R] : MGL n R :=
  weyl R Fin.revPerm

lemma long_apply (i j : Fin n) :
    (long n R).val i j = if i = j.rev then 1 else 0 := rfl

section Transpose

variable (g h : MGL n R)

/-- Transpose on GL. -/
def transpose (g : MGL n R) : MGL n R where
  val := g.valᵀ
  inv := (g⁻¹).valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

@[simp]
lemma val_transpose : g.transpose.val = g.valᵀ := rfl

@[simp]
lemma transpose_transpose : g.transpose.transpose = g := rfl

@[simp]
lemma transpose_one : transpose (1 : MGL n R) = 1 := Units.ext Matrix.transpose_one

@[simp]
lemma transpose_mul : transpose (g * h) = h.transpose * g.transpose :=
  Units.ext (Matrix.transpose_mul _ _)

lemma transpose_inv : transpose (g⁻¹) = g.transpose⁻¹ := rfl

/-- The contragredient automorphism `g ↦ (g⁻¹)ᵀ`. -/
def contragredient : MGL n R ≃* MGL n R where
  toFun x := transpose (x⁻¹)
  invFun x := transpose (x⁻¹)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by rw [mul_inv_rev, transpose_mul]

lemma contragredient_apply : contragredient g = transpose (g⁻¹) := rfl

@[simp]
lemma contragredient_symm :
    (contragredient (n := n) (R := R)).symm = contragredient := rfl

@[simp]
lemma contragredient_contragredient : contragredient (contragredient g) = g := rfl

end Transpose

/-- Last standard basis vector (or zero for rank zero). -/
def eLast (n : ℕ) (R : Type) [CommRing R] : Fin n → R :=
  fun i => if i.val + 1 = n then 1 else 0

lemma eLast_apply (i : Fin n) : eLast n R i = if i.val + 1 = n then 1 else 0 := rfl

lemma eLast_succ : eLast (n+1) R = Pi.single (Fin.last n) 1 := by
  ext i
  simp [eLast_apply, Pi.single_apply, Fin.ext_iff]

/-- Last row on GL (or zero for rank zero). -/
def lastRow (g : MGL n R) : Fin n → R := eLast n R ᵥ* g.val

@[simp]
lemma lastRow_apply (g : MGL (n+1) R) (j : Fin (n+1)) :
    lastRow g j = g.val (Fin.last n) j := by simp [lastRow, eLast_succ]

@[simp]
lemma lastRow_one : lastRow (1 : MGL n R) = eLast n R :=
  Matrix.vecMul_one _

lemma lastRow_mul (g h : MGL n R) :
    lastRow (g * h) = lastRow g ᵥ* h.val := (Matrix.vecMul_vecMul _ _ _).symm

/-- Mirabolic subgroup. -/
def mirab (n : ℕ) (R : Type) [CommRing R] : Subgroup (MGL n R) where
  carrier := {g | lastRow g = eLast n R}
  one_mem' := lastRow_one
  mul_mem' := by
    intro g h (hg : lastRow g = _) hh
    change lastRow (g * h) = _
    rw [lastRow_mul, hg]
    exact hh
  inv_mem' := by
    intro g (hg : lastRow g = _)
    change lastRow (g⁻¹) = _
    conv_lhs =>
      unfold lastRow
      rw [← hg, ← lastRow_mul]
    rw [mul_inv_cancel, lastRow_one]

lemma mem_mirab {g : MGL n R} : g ∈ mirab n R ↔ lastRow g = eLast n R := .rfl

end

end OAI.NumberTheory.Langlands.MGL
