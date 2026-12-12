module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Matrix helpers

Background. In particular realification determinant, for convenience of clients
(also included in the complexAction package of laws).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

variable {ι κ ν μ : Type}

lemma dialMatrix_eq (ι : Type) [DecidableEq ι] (s : ℝ) :
    dialMatrix ι s = Real.exp s • (1 : Matrix ι ι ℝ) := by
  unfold dialMatrix; congr; exact Subsingleton.elim ..

lemma det_dialMatrix (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) :
    (dialMatrix ι s).det = (Real.exp s) ^ Fintype.card ι := by
  simp [dialMatrix_eq]

lemma dialMatrix_det_ne (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) :
    (dialMatrix ι s).det ≠ 0 := by
  rw [det_dialMatrix]
  positivity

open scoped Kronecker in
lemma mixMatrix_eq {R : Type} [Semiring R] (ι : Type) [DecidableEq ι]
    (g : Matrix κ κ R) :
    mixMatrix ι g = g ⊗ₖ (1 : Matrix ι ι R) := by
  unfold mixMatrix; congr; exact Subsingleton.elim ..

lemma realify_det [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℂ) :
    (realify g).det = ‖g.det‖ ^ 2 := by
  let e := (Equiv.refl ι).prodCongr finTwoEquiv.symm
  let f := (Algebra.leftMulMatrix Complex.basisOneI).toRingHom
  have he : realify g = (Matrix.comp _ _ _ _ _ (g.map f)).submatrix e e := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.submatrix_apply, Matrix.comp_apply, Matrix.map_apply]
    simp only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.leftMulMatrix_complex]
    cases a <;> cases b <;> rfl
  rw [he, Matrix.det_submatrix_equiv_self, ← Matrix.det_det]
  simp only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ← Algebra.norm_eq_matrix_det, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

lemma realify_det_ne [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℂ} (h : g.det ≠ 0) :
    (realify g).det ≠ 0 := (realify_det g).symm ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr h)

lemma realify_one [DecidableEq ι] : realify (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> cases a <;> cases b <;> simp [realify, Matrix.one_apply, h]

lemma realify_mul [Fintype κ] (g : Matrix ι κ ℂ) (h : Matrix κ ν ℂ) :
    realify (g * h) = realify g * realify h := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;>
    simp [realify, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_add_distrib] <;> ring

lemma realify_zero : realify (0 : Matrix ι κ ℂ) = 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [realify]

lemma realify_inv [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℂ) :
    realify g⁻¹ = (realify g)⁻¹ := by
  by_cases h : g.det = 0
  · rw [Matrix.inv_def, Matrix.inv_def, realify_det]
    simp [h, realify_zero]
  · exact (Matrix.inv_eq_right_inv (by
      rw [← realify_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), realify_one])).symm

lemma realify_add (g h : Matrix ι κ ℂ) :
    realify (g+h) = realify g + realify h := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [realify, add_comm]

lemma realify_neg (g : Matrix ι κ ℂ) :
    realify (-g) = -realify g := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [realify]

lemma realify_sub (g h : Matrix ι κ ℂ) :
    realify (g-h) = realify g - realify h := by
  simp only [sub_eq_add_neg, realify_add, realify_neg]

lemma realify_smul (r : ℝ) (g : Matrix ι κ ℂ) :
    realify (r • g) = r • realify g := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [realify]

lemma realify_smul_real (r : ℝ) (g : Matrix ι κ ℂ) :
    realify ((r : ℂ) • g) = r • realify g := by
  simp [realify_smul]

lemma realify_conjTranspose (g : Matrix ι κ ℂ) :
    realify g.conjTranspose = (realify g).conjTranspose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [realify]

lemma realify_star (g : Matrix ι ι ℂ) :
    realify (star g) = star (realify g) := realify_conjTranspose g

lemma realify_submatrix (g : Matrix ι κ ℂ) (f : ν → ι) (h : μ → κ) :
    realify (g.submatrix f h) = (realify g).submatrix (Prod.map f id) (Prod.map h id) := rfl

lemma realify_reindex (e : ι ≃ ν) (f : κ ≃ μ) (g : Matrix ι κ ℂ) :
    realify (Matrix.reindex e f g) =
      Matrix.reindex (e.prodCongr (Equiv.refl _)) (f.prodCongr (Equiv.refl _)) (realify g) := rfl

lemma realify_fromBlocks (a : Matrix ι κ ℂ) (b : Matrix ι μ ℂ)
    (c : Matrix ν κ ℂ) (d : Matrix ν μ ℂ) :
    realify (Matrix.fromBlocks a b c d) =
      Matrix.reindex (Equiv.sumProdDistrib ..).symm (Equiv.sumProdDistrib ..).symm
        (Matrix.fromBlocks (realify a) (realify b) (realify c) (realify d)) := by
  ext ⟨_ | _, i⟩ ⟨_ | _, j⟩ <;> rfl

lemma continuous_realify :
    Continuous (realify : Matrix ι κ ℂ → _) := by
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp only [realify, Matrix.of_apply] <;> fun_prop

end OAI.NumberTheory.Transcendence.PeriodBounds
