module

public import OAI.Probability.Langlands.Cov.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Outer products on covariance wires
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius InnerProductSpace

namespace OAI.Probability.Langlands.Cov

abbrev Vec (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ev (F : Frame ι) : Vec ι →ₗ[ℂ] Vec ι := Matrix.toLpLin 2 2 F.val

lemma ofLp_ev (F : Frame ι) (x : Vec ι) : (ev F x).ofLp = F.val *ᵥ x.ofLp := rfl

@[simp] lemma ev_one : ev (1 : Frame ι) = .id := by
  simp [ev]

lemma ev_mul (F G : Frame ι) : ev (F * G) = ev F ∘ₗ ev G := Matrix.toLpLin_mul 2 2 2 ..

lemma inv_ev (F : Frame ι) : Function.LeftInverse (ev F⁻¹) (ev F) := by
  intro x
  change ((ev F⁻¹) ∘ₗ ev F) x = _
  simp [← ev_mul]

lemma ev_injective (F : Frame ι) : Function.Injective (ev F) := (inv_ev F).injective

lemma inner_ev (F : Frame ι) (x y : Vec ι) :
    ⟪ev F x, y⟫_ℂ = ⟪x, ev (star F) y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_ev, ofLp_ev, Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  exact dotProduct_comm ..

end OAI.Probability.Langlands.Cov

namespace OAI.Probability.Langlands.Herm
open Cov
variable {ι : Type*} [Fintype ι]

def square (x : Vec ι) : Herm ι :=
  mk (Matrix.vecMulVec x.ofLp (star x.ofLp)) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star])

@[simp] lemma val_square (x : Vec ι) :
    (square x).val = Matrix.vecMulVec x.ofLp (star x.ofLp) := rfl


def cross (x y : Vec ι) : Herm ι :=
  mk (Matrix.vecMulVec x.ofLp (star y.ofLp) +
      Matrix.vecMulVec y.ofLp (star x.ofLp)) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
      Matrix.conjTranspose_vecMulVec, star_star, star_star, add_comm])

@[simp] lemma val_cross (x y : Vec ι) :
    (cross x y).val = Matrix.vecMulVec x.ofLp (star y.ofLp) +
      Matrix.vecMulVec y.ofLp (star x.ofLp) := rfl

@[simp] lemma square_zero : square (0 : Vec ι) = 0 := by
  apply Herm.ext
  simp

lemma square_smul (c : ℂ) (x : Vec ι) :
    square (c • x) = ‖c‖ ^ 2 • square x := by
  apply Herm.ext
  rw [val_square, WithLp.ofLp_smul, Matrix.smul_vecMulVec, star_smul,
    Matrix.vecMulVec_smul, smul_smul, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.coe_smul]
  rfl

lemma square_smul_real (c : ℝ) (x : Vec ι) :
    square (c • x) = c ^ 2 • square x := by
  simpa using square_smul (c : ℂ) x

lemma square_add (x y : Vec ι) :
    square (x + y) = square x + square y + cross x y := by
  apply Herm.ext
  rw [val_square, WithLp.ofLp_add, star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add,
    Matrix.vecMulVec_add, val_add, val_add, val_square, val_square, val_cross]
  abel

lemma cross_self (x : Vec ι) : cross x x = (2 : ℝ) • square x := by
  rw [two_smul ℝ]
  rfl


lemma cross_comm (x y : Vec ι) : cross x y = cross y x := Herm.ext (add_comm ..)

lemma cross_add (x y z : Vec ι) : cross x (y + z) = cross x y + cross x z := by
  apply Herm.ext
  rw [val_cross, WithLp.ofLp_add, star_add, Matrix.vecMulVec_add, Matrix.add_vecMulVec,
    val_add, val_cross, val_cross]
  abel

lemma cross_smul_real (x y : Vec ι) (c : ℝ) : cross x (c • y) = c • cross x y := by
  apply Herm.ext
  rw [val_cross, WithLp.ofLp_smul, star_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    val_smul, val_cross, smul_add, star_trivial]

def crossRight (x : Vec ι) : Vec ι →ₗ[ℝ] Herm ι where
  toFun := cross x
  map_add' := cross_add x
  map_smul' c y := cross_smul_real x y c

@[simp] lemma crossRight_apply (x y : Vec ι) : crossRight x y = cross x y := rfl

lemma cross_smul_swap (x y : Vec ι) (c : ℂ) :
    cross (c • x) y = cross x (star c • y) := by
  apply Herm.ext
  rw [val_cross, WithLp.ofLp_smul, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    val_cross, WithLp.ofLp_smul, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    star_star]

lemma inner_square [DecidableEq ι] (H : Herm ι) (x : Vec ι) :
    ⟪H, square x⟫_ℝ = (⟪x, Matrix.toLpLin 2 2 H.val x⟫_ℂ).re := by
  rw [inner_eq_trace, val_square]
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

lemma square_apply [DecidableEq ι] (x y : Vec ι) :
    Matrix.toLpLin 2 2 (square x).val y = ⟪x, y⟫_ℂ • x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_smul, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, val_square,
    Matrix.vecMulVec_mulVec]
  exact op_smul_eq_smul ..

lemma inner_square_square (x y : Vec ι) :
    ⟪square x, square y⟫_ℝ = ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  classical
  rw [inner_square, square_apply, inner_smul_right, ← inner_conj_symm y x, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

@[simp] lemma norm_square (x : Vec ι) : ‖square x‖ = ‖x‖ ^ 2 := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← real_inner_self_eq_norm_sq,
    inner_square_square, inner_self_eq_norm_sq_to_K]
  simp

@[fun_prop] lemma continuous_square : Continuous (square (ι := ι)) := by
  have e : Topology.IsEmbedding (val (ι := ι)) := .subtypeVal
  refine e.continuous_iff.mpr ?_
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Vec ι ↦ x i * star (x j))
  fun_prop

end OAI.Probability.Langlands.Herm
