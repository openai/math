module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Affine representation with probes

Interface used on both sides of the logarithm argument: the mobile system works for
any representation of this type; the application uses a particular one containing
all multinomial coordinates in a box of bounded degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix

/-- Integral representation of the group `x ↦ c*x + a` of affine homotheties.
Equipped with probes: selected integral translations such that pulling back
a distinguished weight-0 coordinate under them gives a basis in characteristic zero. -/
structure AffRep (I B : Type) [Fintype B] [DecidableEq B] where
  mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) : Matrix B B R
  map_mat {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Rˣ) (a : I → R) :
    (mat c a).map f = mat (Units.map f.toMonoidHom c) (fun i => f (a i))
  mat_one {R : Type} [CommRing R] : mat (1 : Rˣ) 0 = 1
  mul_mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    mat c a * mat d b = mat (c * d) (a + (c : R) • b)
  reader : B
  read_mat {R : Type} [CommRing R] (c : Rˣ) (x : B → R) : (mat c 0 *ᵥ x) reader = x reader
  probe : B → I → ℤ
  probe_det : (Matrix.of fun b b' => mat 1 (probe b) reader b').det ≠ 0

namespace AffRep

attribute [simp] mat_one read_mat

variable {I B : Type} [Fintype B] [DecidableEq B] (A : AffRep I B)
variable {R S : Type} [CommRing R] [CommRing S]

lemma map_mat_apply (f : R →+* S) (c : Rˣ) (a : I → R) (b b' : B) :
    f (A.mat c a b b') =
      A.mat (Units.map f.toMonoidHom c) (fun i => f (a i)) b b' :=
  congrFun (congrFun (A.map_mat f c a) b) b'

def gl (c : Rˣ) (a : I → R) : Matrix.GeneralLinearGroup B R where
  val := A.mat c a
  inv := A.mat c⁻¹ (-((↑(c⁻¹) : R) • a))
  val_inv := by rw [mul_mat]; simp [smul_smul]
  inv_val := by rw [mul_mat]; simp

@[simp] lemma val_gl (c : Rˣ) (a : I → R) : (A.gl c a).val = A.mat c a := rfl

lemma isUnit_mat (c : Rˣ) (a : I → R) : IsUnit (A.mat c a) := ⟨_, val_gl A c a⟩

@[simp] lemma gl_one : A.gl (1 : Rˣ) 0 = 1 := Units.ext A.mat_one

lemma mul_gl (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    A.gl c a * A.gl d b = A.gl (c * d) (a + (c : R) • b) :=
  Units.ext (A.mul_mat c a d b)

lemma inv_gl (c : Rˣ) (a : I → R) :
    (A.gl c a)⁻¹ = A.gl c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  Units.ext rfl

lemma inv_mat (c : Rˣ) (a : I → R) :
    (A.mat c a)⁻¹ = A.mat c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  (Matrix.GeneralLinearGroup.coe_inv (A.gl c a)).symm

lemma map_gl (f : R →+* S) (c : Rˣ) (a : I → R) :
    Matrix.GeneralLinearGroup.map f (A.gl c a) =
      A.gl (Units.map f.toMonoidHom c) (fun i => f (a i)) :=
  Units.ext (A.map_mat f c a)

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
