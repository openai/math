module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Tactic.LinearCombination

/- The equivalence uses Mathlib’s general linear group. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


/-- Like identity but blocks unfolding. -/
def curtain {α : Sort*} (x : α) : α := Classical.choose (show ∃ y, y = x from ⟨x,rfl⟩)

lemma curtain_eq {α : Sort*} (x : α) : curtain x = x := Classical.choose_spec (show ∃ y, y = x from ⟨x,rfl⟩)

/-- Matrices with unit determinant. Entries in row-major order. -/
@[ext] structure GL2 (R : Type*) [CommRing R] where
  a : R
  b : R
  c : R
  d : R
  unit : IsUnit (a * d - b * c)

namespace GL2

variable {R S : Type*} [CommRing R] [CommRing S]
variable (X Y : GL2 R)

instance : One (GL2 R) := ⟨⟨1, 0, 0, 1, by simp⟩⟩


@[simp] lemma one_a : (1 : GL2 R).a = 1 := rfl
@[simp] lemma one_b : (1 : GL2 R).b = 0 := rfl
@[simp] lemma one_c : (1 : GL2 R).c = 0 := rfl
@[simp] lemma one_d : (1 : GL2 R).d = 1 := rfl

def product : GL2 R :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d, by
    convert X.unit.mul Y.unit using 1
    ring⟩

instance : Mul (GL2 R) := ⟨curtain product⟩

lemma mul_eq : X * Y = product X Y := by
  change curtain product X Y = _
  rw [curtain_eq]

@[simp] lemma mul_a : (X * Y).a = X.a * Y.a + X.b * Y.c := by rw [mul_eq]; rfl
@[simp] lemma mul_b : (X * Y).b = X.a * Y.b + X.b * Y.d := by rw [mul_eq]; rfl
@[simp] lemma mul_c : (X * Y).c = X.c * Y.a + X.d * Y.c := by rw [mul_eq]; rfl
@[simp] lemma mul_d : (X * Y).d = X.c * Y.b + X.d * Y.d := by rw [mul_eq]; rfl

instance : Monoid (GL2 R) where
  one_mul X := by ext <;> simp
  mul_one X := by ext <;> simp
  mul_assoc X Y Z := by ext <;> simp <;> ring

/-- Determinant valued in units. -/
def det : GL2 R →* Rˣ where
  toFun X := X.unit.unit
  map_one' := Units.ext (by change 1 * 1 - 0 * 0 = (1 : R); simp)
  map_mul' X Y := Units.ext (by simp; ring)

lemma val_det : (det X : R) = X.a * X.d - X.b * X.c := rfl

def inverse : GL2 R :=
  let v := (det X)⁻¹
  ⟨v * X.d, (v : R) * (-X.b), (v : R) * (-X.c), (v : R) * X.a, by
    convert (v.isUnit.mul v.isUnit).mul X.unit using 1
    ring⟩

instance : Inv (GL2 R) := ⟨curtain inverse⟩

lemma inv_eq : X⁻¹ = inverse X := by
  change curtain inverse X = _
  rw [curtain_eq]

lemma inv_a : (X⁻¹).a = ↑((det X)⁻¹) * X.d := by rw [inv_eq]; rfl
lemma inv_b : (X⁻¹).b = ↑((det X)⁻¹) * (-X.b) := by rw [inv_eq]; rfl
lemma inv_c : (X⁻¹).c = ↑((det X)⁻¹) * (-X.c) := by rw [inv_eq]; rfl
lemma inv_d : (X⁻¹).d = ↑((det X)⁻¹) * X.a := by rw [inv_eq]; rfl

instance : Group (GL2 R) where
  inv_mul_cancel X := by
    have e : (↑((det X)⁻¹) : R) * (X.a * X.d - X.b * X.c) = 1 := Units.inv_mul _
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d,
      one_a, one_b, one_c, one_d]
    · linear_combination e
    · ring
    · ring
    · linear_combination e

/-! ### Change of scalars -/

variable (f : R →+* S)

/-- Change of rings. -/
def map : GL2 R →* GL2 S where
  toFun X :=
    ⟨f X.a, f X.b, f X.c, f X.d, by simpa using X.unit.map f⟩
  map_one' := by ext <;> simp
  map_mul' X Y := by ext <;> simp

@[simp] lemma map_a : (map f X).a = f X.a := rfl
@[simp] lemma map_b : (map f X).b = f X.b := rfl
@[simp] lemma map_c : (map f X).c = f X.c := rfl
@[simp] lemma map_d : (map f X).d = f X.d := rfl

@[simp] lemma det_map : det (map f X) = Units.map f (det X) := by
  ext
  simp [val_det]

lemma map_injective (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y h
  simpa [GL2.ext_iff, hf.eq_iff] using h

lemma map_comp {T : Type*} [CommRing T] (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) := rfl

/-! ### Elementary matrices -/

variable (u : Rˣ) (x y : R)

/-- Scalar matrix. -/
def scalar : Rˣ →* GL2 R where
  toFun u := ⟨u, 0, 0, u, by simp⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

@[simp] lemma scalar_a : (scalar u).a = u := rfl
@[simp] lemma scalar_b : (scalar u).b = 0 := rfl
@[simp] lemma scalar_c : (scalar u).c = 0 := rfl
@[simp] lemma scalar_d : (scalar u).d = u := rfl
@[simp] lemma det_scalar : det (scalar u) = u ^ 2 := by ext; simp [val_det, pow_two]

@[simp] lemma map_scalar : map f (scalar u) = scalar (Units.map f u) := by
  ext <;> simp

/-- Diagonal matrix (unit in top left). -/
def diagA : Rˣ →* GL2 R where
  toFun u := ⟨u, 0, 0, 1, by simp⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

@[simp] lemma diagA_a : (diagA u).a = u := rfl
@[simp] lemma diagA_b : (diagA u).b = 0 := rfl
@[simp] lemma diagA_c : (diagA u).c = 0 := rfl
@[simp] lemma diagA_d : (diagA u).d = 1 := rfl
@[simp] lemma det_diagA : det (diagA u) = u := by ext; simp [val_det]

@[simp] lemma map_diagA : map f (diagA u) = diagA (Units.map f u) := by
  ext <;> simp

/-- Diagonal matrix (unit in bottom right). -/
def diagD : Rˣ →* GL2 R where
  toFun u := ⟨1, 0, 0, u, by simp⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

@[simp] lemma diagD_a : (diagD u).a = 1 := rfl
@[simp] lemma diagD_b : (diagD u).b = 0 := rfl
@[simp] lemma diagD_c : (diagD u).c = 0 := rfl
@[simp] lemma diagD_d : (diagD u).d = u := rfl
@[simp] lemma det_diagD : det (diagD u) = u := by ext; simp [val_det]

@[simp] lemma map_diagD : map f (diagD u) = diagD (Units.map f u) := by
  ext <;> simp

/-- The upper elementary unipotent. -/
def upper : GL2 R := ⟨1, x, 0, 1, by simp⟩

@[simp] lemma upper_a : (upper x).a = 1 := rfl
@[simp] lemma upper_b : (upper x).b = x := rfl
@[simp] lemma upper_c : (upper x).c = 0 := rfl
@[simp] lemma upper_d : (upper x).d = 1 := rfl
@[simp] lemma det_upper : det (upper x) = 1 := by ext; simp [val_det]
@[simp] lemma upper_zero : upper (0 : R) = 1 := rfl
lemma upper_add : upper (x + y) = upper x * upper y := by
  ext <;> simp [add_comm]
lemma upper_neg : upper (-x) = (upper x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← upper_add]
  simp

@[simp] lemma map_upper : map f (upper x) = upper (f x) := by
  ext <;> simp

/-- The lower elementary unipotent. -/
def lower : GL2 R := ⟨1, 0, x, 1, by simp⟩

@[simp] lemma lower_a : (lower x).a = 1 := rfl
@[simp] lemma lower_b : (lower x).b = 0 := rfl
@[simp] lemma lower_c : (lower x).c = x := rfl
@[simp] lemma lower_d : (lower x).d = 1 := rfl
@[simp] lemma det_lower : det (lower x) = 1 := by ext; simp [val_det]
@[simp] lemma lower_zero : lower (0 : R) = 1 := rfl
lemma lower_add : lower (x + y) = lower x * lower y := by
  ext <;> simp
lemma lower_neg : lower (-x) = (lower x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← lower_add]
  simp

@[simp] lemma map_lower : map f (lower x) = lower (f x) := by
  ext <;> simp

/-- Standard S matrix. -/
def turn : GL2 R := ⟨0, -1, 1, 0, by simp⟩

@[simp] lemma turn_a : (turn : GL2 R).a = 0 := rfl
@[simp] lemma turn_b : (turn : GL2 R).b = -1 := rfl
@[simp] lemma turn_c : (turn : GL2 R).c = 1 := rfl
@[simp] lemma turn_d : (turn : GL2 R).d = 0 := rfl
@[simp] lemma det_turn : det (turn : GL2 R) = 1 := by ext; simp [val_det]
@[simp] lemma map_turn : map f turn = turn := by ext <;> simp

lemma diagA_mul_diagD : diagA u * diagD u = scalar u := by ext <;> simp

lemma scalar_commute : Commute (scalar u) X := by
  unfold Commute SemiconjBy
  ext <;> simp [mul_comm]

instance [Finite R] : Finite (GL2 R) :=
  Finite.of_injective (fun X => (X.a, X.b, X.c, X.d)) (by
    intro X Y h
    simpa [GL2.ext_iff] using h)

/-! ### Equivalence with mathlib GL -/

open scoped Matrix

def mat : GL2 R →* Matrix (Fin 2) (Fin 2) R where
  toFun X := !![X.a, X.b; X.c, X.d]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma mat_00 : mat X 0 0 = X.a := rfl
@[simp] lemma mat_01 : mat X 0 1 = X.b := rfl
@[simp] lemma mat_10 : mat X 1 0 = X.c := rfl
@[simp] lemma mat_11 : mat X 1 1 = X.d := rfl
@[simp] lemma det_mat : (mat X).det = det X := by simp [Matrix.det_fin_two, val_det]

lemma mat_eq : mat X = !![X.a, X.b; X.c, X.d] := rfl

/-- From mathlib GL. -/
def ofGL : Matrix.GeneralLinearGroup (Fin 2) R →* GL2 R where
  toFun M :=
    ⟨M 0 0, M 0 1, M 1 0, M 1 1, by
      simpa [Matrix.det_fin_two] using M.det.isUnit⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable (M : Matrix.GeneralLinearGroup (Fin 2) R)

@[simp] lemma ofGL_a : (ofGL M).a = M 0 0 := rfl
@[simp] lemma ofGL_b : (ofGL M).b = M 0 1 := rfl
@[simp] lemma ofGL_c : (ofGL M).c = M 1 0 := rfl
@[simp] lemma ofGL_d : (ofGL M).d = M 1 1 := rfl

@[simp] lemma mat_ofGL : mat (ofGL M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Equivalence with mathlib GL. -/
def toGL : GL2 R ≃* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun X := (mat (R := R)).toHomUnits X
  map_mul' X Y := Units.ext (map_mul mat X Y)
  invFun := ofGL
  left_inv _ := rfl
  right_inv M := Units.ext (mat_ofGL M)

@[simp] lemma val_toGL : (toGL X).val = mat X := rfl
@[simp] lemma ofGL_toGL : ofGL (toGL X) = X := rfl
@[simp] lemma symm_toGL : toGL.symm M = ofGL M := rfl
@[simp] lemma toGL_ofGL : toGL (ofGL M) = M := toGL.apply_symm_apply M

@[simp] lemma det_toGL : (toGL X).det = det X := Units.ext (det_mat X)
@[simp] lemma det_ofGL : det (ofGL M) = M.det := by rw [← det_toGL, toGL_ofGL]

lemma mat_injective : Function.Injective (mat (R := R)) := by
  intro X Y h
  exact toGL.injective (Units.ext h)

lemma mat_map : mat (map f X) = (mat X).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- From mathlib SL. -/
def ofSL : Matrix.SpecialLinearGroup (Fin 2) R →* GL2 R :=
  ofGL.comp Matrix.SpecialLinearGroup.toGL

variable (g : Matrix.SpecialLinearGroup (Fin 2) R)

@[simp] lemma mat_ofSL : mat (ofSL g) = g := mat_ofGL _

@[simp] lemma ofSL_a : (ofSL g).a = g 0 0 := rfl
@[simp] lemma ofSL_b : (ofSL g).b = g 0 1 := rfl
@[simp] lemma ofSL_c : (ofSL g).c = g 1 0 := rfl
@[simp] lemma ofSL_d : (ofSL g).d = g 1 1 := rfl

@[simp] lemma det_ofSL : det (ofSL g) = 1 := by simp [ofSL]

lemma ofSL_injective : Function.Injective (ofSL (R := R)) := by
  intro g h e
  exact Subtype.ext (by simpa using congrArg mat e)

lemma exists_ofSL (h : det X = 1) : ∃ g, ofSL g = X :=
  ⟨⟨mat X, by simp [h]⟩, rfl⟩

end GL2

/-- The integral special linear group. -/
abbrev SG := Matrix.SpecialLinearGroup (Fin 2) ℤ

end OAI.NumberTheory.RankCircuits.XL.Auto
