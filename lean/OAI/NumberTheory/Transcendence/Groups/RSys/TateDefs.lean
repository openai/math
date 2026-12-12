module

public import Mathlib.LinearAlgebra.Matrix.Unique
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Twists by lines

For a comparison system `X` and any system `t` on a line (index type `Unit`):

* `X.lineTwist t`: tensor product, indexed just like `X`.
* `t.linePow a`: integer tensor power.
* `X.tateTwist t a` = `X.lineTwist (t.linePow a)`; to use with Tate line.

Includes compatibility with morphisms, subobjects, subquotients and tensor operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

section matrix

variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]

/-- One-by-one invertible matrices are units. -/
def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv

lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl

lemma gl1_symm_val (a : Rˣ) : (gl1.symm a).val () () = a.val := rfl

lemma gl1_eq_det (g : GL Unit R) : gl1 g = g.det :=
  Units.ext (Matrix.det_unique g.val).symm

@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl

@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())

lemma gl1_symm_eq_scalar (a : Rˣ) : gl1.symm a = GeneralLinearGroup.scalar Unit a :=
  gl1.injective (by simp)

lemma gl1_smul_eq (g h : GL Unit R) : gl1 g • h = g * h :=
  gl1.injective (by simp)

lemma gl_unit_comm (g h : GL Unit R) : g * h = h * g :=
  gl1.injective (by simp [mul_comm])

lemma gl_smul_val (a : Rˣ) (g : GL n R) : (a • g).val = a.val • g.val := rfl

lemma gl_smul_inv_val (a : Rˣ) (g : GL n R) :
    ((a • g)⁻¹).val = (a⁻¹).val • (g⁻¹).val := rfl

lemma gl_smul_inv (a : Rˣ) (g : GL n R) : (a • g)⁻¹ = a⁻¹ • g⁻¹ := Units.ext rfl

lemma gl_smul_mul (a : Rˣ) (g h : GL n R) : a • g * h = a • (g * h) :=
  Units.ext (smul_mul_assoc a g.val h.val)

lemma gl_mul_smul (a : Rˣ) (g h : GL n R) : g * a • h = a • (g * h) :=
  Units.ext (_root_.mul_smul_comm a g.val h.val)

lemma gl_smul_mul_smul (a : Rˣ) (g : GL n R) (b : Rˣ) (h : GL n R) :
    a • g * b • h = (a * b) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, mul_smul]

lemma gl_smul_eq_scalar (a : Rˣ) (g : GL n R) :
    a • g = GeneralLinearGroup.scalar n a * g :=
  Units.ext (Algebra.smul_def a.val g.val)

lemma gl_smul_zpow (a : Rˣ) (g : GL n R) (z : ℤ) :
    (a • g) ^ z = (a ^ z) • (g ^ z) := by
  rw [gl_smul_eq_scalar, gl_smul_eq_scalar, map_zpow,
    Commute.mul_zpow (GeneralLinearGroup.scalar_commute ..)]

lemma gl1_smul_eq_reindex (t : GL Unit R) (g : GL n R) :
    gl1 t • g = glReindex (Equiv.prodPUnit n) (glTens (g, t)) := by
  ext i j
  exact _root_.mul_comm (t.val () ()) (g.val i j)

lemma glDual_unit (g : GL Unit R) : glDual g = g⁻¹ := Units.ext rfl

lemma glDual_smul (a : Rˣ) (g : GL n R) : glDual (a • g) = a⁻¹ • glDual g := Units.ext rfl

variable {m : Type*} [DecidableEq m] [Fintype m]

lemma glSum_smul (a : Rˣ) (g : GL n R) (h : GL m R) :
    glSum (a • g, a • h) = a • glSum (g, h) := by
  rw [Units.ext_iff, glSum_val, gl_smul_val _ (glSum _), glSum_val, fromBlocks_smul,
    smul_zero, smul_zero]
  rfl

lemma glTens_smul_left (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (a • g, h) = a • glTens (g, h) :=
  Units.ext (smul_kronecker a g.val h.val)

lemma glTens_smul_right (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (g, a • h) = a • glTens (g, h) :=
  Units.ext (kronecker_smul a g.val h.val)

lemma glReindex_smul (e : n ≃ m) (a : Rˣ) (g : GL n R) :
    glReindex e (a • g) = a • glReindex e g := rfl

variable {S : Type*} [CommRing S]

lemma gl1_map (σ : R →+* S) (t : GL Unit R) :
    gl1 (GeneralLinearGroup.map σ t) = Units.map σ.toMonoidHom (gl1 t) := rfl

lemma gl_map_smul (σ : R →+* S) (a : Rˣ) (g : GL n R) :
    GeneralLinearGroup.map σ (a • g) = Units.map σ.toMonoidHom a • GeneralLinearGroup.map σ g := by
  rw [gl_smul_eq_scalar, map_mul, GeneralLinearGroup.map_scalar, ← gl_smul_eq_scalar]
  rfl

end matrix

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)

/-- Tensor with a line (with unchanged indexing). -/
@[simps]
def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i

/-- Tensor power of a line. -/
@[simps]
def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a

/-- Tate twist X(a): tensor with the a-th power of a line t. -/
def tateTwist (a : ℤ) : RSys K I n := X.lineTwist (t.linePow a)

@[simp] lemma tateTwist_P (a : ℤ) : (X.tateTwist t a).P = (gl1 t.P ^ a) • X.P := by
  rw [tateTwist, lineTwist_P, linePow_P, map_zpow]

@[simp] lemma tateTwist_T (a : ℤ) (i : I) :
    (X.tateTwist t a).T i = (gl1 (t.T i) ^ a) • X.T i := by
  rw [tateTwist, lineTwist_T, linePow_T, map_zpow]

lemma lineTwist_eq_tens :
    X.lineTwist t = (X.tens t).reindex (Equiv.prodPUnit n) :=
  RSys.ext (gl1_smul_eq_reindex ..) (funext fun _ => gl1_smul_eq_reindex ..)

lemma lineTwist_comm : t.lineTwist t' = t'.lineTwist t := by
  simp only [RSys.ext_iff, funext_iff, lineTwist_P, lineTwist_T, gl1_smul_eq, gl_unit_comm,
    implies_true, and_self]

@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma unit_lineTwist : (unit K I).lineTwist t = t := by
  rw [lineTwist_comm, lineTwist_unit]

lemma lineTwist_assoc :
    (X.lineTwist t).lineTwist t' = X.lineTwist (t.lineTwist t') := by
  simp [RSys.ext_iff, funext_iff, mul_smul]

@[simp] lemma lineTwist_dual_self : t.lineTwist t.dual = unit K I := by
  simp [RSys.ext_iff, funext_iff, gl1_smul_eq, glDual_unit, -map_inv]

@[simp] lemma lineTwist_lineTwist_dual : (X.lineTwist t).lineTwist t.dual = X := by
  rw [lineTwist_assoc, lineTwist_dual_self, lineTwist_unit]

@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]

@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]

lemma linePow_neg (a : ℤ) : t.linePow (-a) = (t.linePow a).dual := by
  simp [RSys.ext_iff, funext_iff, glDual_unit]

@[simp] lemma linePow_neg_one : t.linePow (-1) = t.dual := by rw [linePow_neg, linePow_one]

lemma linePow_add (a b : ℤ) : t.linePow (a + b) = (t.linePow a).lineTwist (t.linePow b) := by
  rw [lineTwist_comm]
  simp [RSys.ext_iff, funext_iff, zpow_add, gl1_smul_eq, -map_zpow]

lemma linePow_mul (a b : ℤ) : t.linePow (a * b) = (t.linePow a).linePow b := by
  simp [RSys.ext_iff, funext_iff, zpow_mul]

lemma tateTwist_add (a b : ℤ) :
    X.tateTwist t (a + b) = (X.tateTwist t a).tateTwist t b := by
  rw [tateTwist, linePow_add, ← lineTwist_assoc, tateTwist, tateTwist]

@[simp] lemma tateTwist_zero : X.tateTwist t 0 = X := by
  rw [tateTwist, linePow_zero, lineTwist_unit]

lemma tateTwist_one : X.tateTwist t 1 = X.lineTwist t := by rw [tateTwist, linePow_one]

@[simp] lemma unit_tateTwist (a : ℤ) : (unit K I).tateTwist t a = t.linePow a :=
  unit_lineTwist ..

lemma tateTwist_dual (a : ℤ) : X.tateTwist t.dual a = X.tateTwist t (-a) := by
  rw [tateTwist, tateTwist, ← linePow_neg_one, ← linePow_mul, neg_one_mul]

@[simp] lemma tateTwist_tateTwist_neg (a : ℤ) :
    (X.tateTwist t a).tateTwist t (-a) = X := by
  rw [← tateTwist_add, add_neg_cancel, tateTwist_zero]

@[simp] lemma tateTwist_neg_tateTwist (a : ℤ) :
    (X.tateTwist t (-a)).tateTwist t a = X := by
  rw [← tateTwist_add, neg_add_cancel, tateTwist_zero]

lemma dual_lineTwist : (X.lineTwist t).dual = X.dual.lineTwist t.dual := by
  simp [RSys.ext_iff, funext_iff, glDual_smul, glDual_unit]

lemma dual_tateTwist (a : ℤ) :
    (X.tateTwist t a).dual = X.dual.tateTwist t (-a) := by
  rw [tateTwist, dual_lineTwist, tateTwist, linePow_neg]

lemma sum_lineTwist : (X.lineTwist t).sum (Y.lineTwist t) = (X.sum Y).lineTwist t :=
  RSys.ext (glSum_smul ..) (funext fun _ => glSum_smul ..)

lemma tens_lineTwist_left : (X.lineTwist t).tens Y = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_left ..) (funext fun _ => glTens_smul_left ..)

lemma tens_lineTwist_right : X.tens (Y.lineTwist t) = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_right ..) (funext fun _ => glTens_smul_right ..)

lemma tens_lineTwist :
    (X.lineTwist t).tens (Y.lineTwist t') = (X.tens Y).lineTwist (t.lineTwist t') := by
  rw [tens_lineTwist_right, tens_lineTwist_left, lineTwist_assoc]

lemma sum_tateTwist (a : ℤ) :
    (X.tateTwist t a).sum (Y.tateTwist t a) = (X.sum Y).tateTwist t a :=
  sum_lineTwist ..

lemma tens_tateTwist_left (a : ℤ) :
    (X.tateTwist t a).tens Y = (X.tens Y).tateTwist t a :=
  tens_lineTwist_left ..

lemma tens_tateTwist_right (a : ℤ) :
    X.tens (Y.tateTwist t a) = (X.tens Y).tateTwist t a :=
  tens_lineTwist_right ..

lemma tens_tateTwist (a b : ℤ) :
    (X.tateTwist t a).tens (Y.tateTwist t b) = (X.tens Y).tateTwist t (a + b) := by
  rw [tens_tateTwist_right, tens_tateTwist_left, tateTwist_add]

/-! ## Morphisms, subquotients -/

@[simp] lemma lineTwist_dR (f : Matrix m n ℂ) :
    (X.lineTwist t).dR (Y.lineTwist t) f = X.dR Y f := by
  rw [dR, dR, lineTwist_P, lineTwist_P, Units.val_smul, gl_smul_inv, Units.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul]

@[simp] lemma tateTwist_dR (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).dR (Y.tateTwist t a) f = X.dR Y f :=
  lineTwist_dR ..

section

variable {X Y}

lemma IsHom.lineTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f where
  rat := h.rat
  rat_dR := by rw [lineTwist_dR]; exact h.rat_dR
  comm i := by
    rw [lineTwist_T, lineTwist_T, gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul,
      h.comm]

lemma IsHom.tateTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) (a : ℤ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f :=
  h.lineTwist _

lemma Subquotient.lineTwist (h : X.Subquotient Y) :
    (X.lineTwist t).Subquotient (Y.lineTwist t) := by
  obtain ⟨u, Z, i, p, him, hii, hpm, hps⟩ := h
  exact ⟨u, Z.lineTwist t, i, p, him.lineTwist t, hii, hpm.lineTwist t, hps⟩

lemma Subquotient.tateTwist (h : X.Subquotient Y) (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) :=
  h.lineTwist _

end

lemma lineTwist_isHom (f : Matrix m n ℂ) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f ↔ X.IsHom Y f :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩

lemma tateTwist_isHom (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f ↔ X.IsHom Y f :=
  lineTwist_isHom ..

lemma lineTwist_subquotient :
    (X.lineTwist t).Subquotient (Y.lineTwist t) ↔ X.Subquotient Y :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩

lemma tateTwist_subquotient (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) ↔ X.Subquotient Y :=
  lineTwist_subquotient ..

@[simp] lemma lineTwist_dRSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).dRSub U = X.dRSub U := by
  rw [dRSub, dRSub, lineTwist_P, gl_smul_val]
  change Submodule.map (Matrix.toLin' _) U = _
  rw [map_smul]
  exact Submodule.map_smul _ _ _ (Units.ne_zero _)

@[simp] lemma tateTwist_dRSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).dRSub U = X.dRSub U :=
  lineTwist_dRSub ..

variable {X} in
lemma IsSub.lineTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) :
    (X.lineTwist t).IsSub U where
  defined := h.defined
  defined_dR := by rw [lineTwist_dRSub]; exact h.defined_dR
  stable i _ hv := by
    rw [lineTwist_T, gl_smul_val, smul_mulVec]
    exact U.smul_mem _ (h.stable i hv)

variable {X} in
lemma IsSub.tateTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) (a : ℤ) :
    (X.tateTwist t a).IsSub U :=
  h.lineTwist _

lemma lineTwist_isSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).IsSub U ↔ X.IsSub U :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩

lemma tateTwist_isSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).IsSub U ↔ X.IsSub U :=
  lineTwist_isSub ..

end RSys

end OAI.NumberTheory.Transcendence.Groups
