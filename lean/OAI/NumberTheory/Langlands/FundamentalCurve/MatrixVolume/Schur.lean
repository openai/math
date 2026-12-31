module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.PSD
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur complements for block matrices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


def schur [Fintype κ] (D : Sq n ι) (B : Rect n ι κ) (C : Sq n κ) :=
  D - B * inverse C * Bᴴ

/-- Determinant power occurring in volume formulas. -/
def factor (a : ℝ) [Fintype ι] (D : Sq n ι) :=
  determinant D ^ (a / n)

lemma Pos.submatrix (h : Pos D) {f : κ → ι} (hf : Function.Injective f) :
    Pos (D.submatrix f f) :=
  h.flat.submatrix (hf.prodMap Function.injective_id)

lemma PSD.hermitian (h : PSD D) : D.IsHermitian :=
  flat_hermitian.mp h.flat.isHermitian

lemma Pos.hermitian (h : Pos D) : D.IsHermitian := h.psd.hermitian

variable {B : Rect n ι κ} {C : Sq n κ}

lemma flat_attach (D : Sq n ι) (B : Rect n ι κ) (C : Sq n κ) :
    flat (attach D B C) = (fromBlocks (flat D) (flat B) (flat B)ᴴ (flat C)).submatrix
      (Equiv.sumProdDistrib ..) (Equiv.sumProdDistrib ..) := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  cases i <;> cases j <;> rfl

lemma Pos.left (h : Pos (attach D B C)) : Pos D := h.submatrix Sum.inl_injective
lemma Pos.right (h : Pos (attach D B C)) : Pos C := h.submatrix Sum.inr_injective

variable [Fintype ι] [Fintype κ]

lemma determinant_eq [DecidableEq ι] (D : Sq n ι) :
    determinant D = (flat D).det.re := by
  unfold determinant
  congr!

lemma Pos.det_pos (h : Pos D) : 0 < determinant D := by
  classical
  rw [determinant_eq]
  exact (Complex.pos_iff.mp h.flat.det_pos).1

lemma Pos.factor_pos (h : Pos D) (a : ℝ) : 0 < factor a D :=
  Real.rpow_pos_of_pos h.det_pos _

lemma pos_iff : Pos D ↔ PSD D ∧ 0 < determinant D := by
  classical
  refine ⟨fun h => ⟨h.psd,h.det_pos⟩, ?_⟩
  rintro ⟨h,h'⟩
  exact h.flat.posDef_iff_det_ne_zero.mpr (fun he => by simp [determinant_eq, he] at h')

lemma Pos.inverse_mul [DecidableEq ι] (hp : Pos D) :
    MatrixVolume.inverse D * D = 1 := by
  simpa [hp.hermitian.eq, hp.inverse.hermitian.eq] using
    congrArg Matrix.conjTranspose hp.mul_inverse

lemma inverse_eq [DecidableEq ι] (h : D * E = 1) : inverse D = E := by
  apply flat.injective
  rw [flat_inverse]
  exact Matrix.inv_eq_right_inv (by rw [← flat_mul,h,flat_one])

lemma psd_attach (hp : Pos C) :
    PSD (attach D B C) ↔ PSD (schur D B C) := by
  classical
  let := hp.flat.isUnit.invertible
  rw [PSD, flat_attach, posSemidef_submatrix_equiv, PSD, schur,
    flat_sub, flat_mul, flat_mul, flat_inverse, flat_conjTranspose]
  exact PosDef.fromBlocks₂₂ _ _ hp.flat

lemma determinant_attach (hp : Pos C) :
    determinant (attach D B C) = determinant C * determinant (schur D B C) := by
  classical
  let := hp.flat.isUnit.invertible
  rw [determinant_eq, determinant_eq, determinant_eq, flat_attach,
    det_submatrix_equiv_self, det_fromBlocks₂₂, schur,
    flat_sub, flat_mul, flat_mul, flat_inverse, flat_conjTranspose,
    Complex.mul_re, ← (Complex.pos_iff.mp hp.flat.det_pos).2,
    zero_mul, sub_zero, invOf_eq_nonsing_inv]

lemma pos_attach (hp : Pos C) :
    Pos (attach D B C) ↔ Pos (schur D B C) := by
  rw [pos_iff, psd_attach hp, determinant_attach hp,
    mul_pos_iff_of_pos_left hp.det_pos, ← pos_iff]

lemma Pos.schur (h : Pos (attach D B C)) : Pos (schur D B C) :=
  (pos_attach h.right).mp h

lemma factor_attach (h : Pos (attach D B C)) (a : ℝ) :
    factor a (attach D B C) = factor a C * factor a (schur D B C) := by
  unfold factor
  rw [determinant_attach h.right, Real.mul_rpow h.right.det_pos.le h.schur.det_pos.le]

omit [Fintype ι] in
lemma Herm.schur (hD : Herm A D) (hB : Over A B) (hC : Herm A C) (hp : Pos C) :
    Herm A (schur D B C) :=
  hD.sub ((hp.herm_inverse hC).sandwich hB)

lemma inverse_attach (h : Pos (attach D B C)) :
    let Y := inverse (schur D B C)
    let X := B * inverse C
    inverse (attach D B C) = attach Y (-(Y*X)) (inverse C + Xᴴ * Y * X) := by
  classical
  intro Y X
  have hy : Yᴴ = Y := h.schur.inverse.hermitian.eq
  have hx : Xᴴ = inverse C * Bᴴ := by
    rw [show X = B * inverse C from rfl, conjTranspose_mul, h.right.inverse.hermitian.eq]
  have h₁ : D * Y = 1 + B * (Xᴴ * Y) := by
    rw [← sub_eq_iff_eq_add, hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.sub_mul]
    exact h.schur.mul_inverse
  have h₂ : C * (Xᴴ * Y) = Bᴴ * Y := by
    rw [← Matrix.mul_assoc, hx, ← Matrix.mul_assoc, h.right.mul_inverse, Matrix.one_mul]
  apply inverse_eq
  rw [attach, attach, fromBlocks_multiply, ← fromBlocks_one,
    conjTranspose_neg, conjTranspose_mul, hy]
  congr 1
  · rw [Matrix.mul_neg, h₁]; abel
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc, h₁, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_assoc B _ X, show B * inverse C = X from rfl]
    abel
  · rw [Matrix.mul_neg,h₂]; abel
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_add,
      h.right.mul_inverse, ← Matrix.mul_assoc C, h₂]
    abel

omit [Fintype ι] [Fintype κ] in
lemma attach_swap (D : Sq n ι) (B : Rect n ι κ) (C : Sq n κ) :
    (attach D B C).submatrix (Equiv.sumComm ..) (Equiv.sumComm ..) = attach C Bᴴ D := by
  simp [attach]

omit [Fintype ι] [Fintype κ] in
lemma psd_attach_swap : PSD (attach D B C) ↔ PSD (attach C Bᴴ D) := by
  constructor <;> intro h <;>
    simpa only [attach_swap, conjTranspose_conjTranspose] using h.submatrix (Equiv.sumComm ..)

/-- The inverse reverses inequalities on the positive cone. -/
lemma inverse_anti (hd : Pos D) (h : PSD (E-D)) : PSD (inverse D - inverse E) := by
  classical
  have he : Pos E := by simpa using hd.add h
  have hi : inverse (inverse D) = D := inverse_eq hd.inverse_mul
  have h₁ : PSD (attach E (1 : Sq n ι) (inverse D)) := by
    rw [psd_attach hd.inverse, schur, hi, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    exact h
  simpa [psd_attach he, schur] using psd_attach_swap.mp h₁

lemma determinant_perm (D : Sq n ι) (e : κ ≃ ι) :
    determinant (D.submatrix e e) = determinant D := by
  classical
  let f := Equiv.prodCongr e (Equiv.refl (Fin n))
  rw [determinant_eq, determinant_eq, show flat (D.submatrix e e) =
    (flat D).submatrix f f from rfl, det_submatrix_equiv_self]

lemma factor_perm (D : Sq n ι) (e : κ ≃ ι) (a : ℝ) :
    factor a (D.submatrix e e) = factor a D := by
  simp only [factor, determinant_perm]

lemma inverse_perm (hp : Pos D) (e : κ ≃ ι) :
    inverse (D.submatrix e e) = (inverse D).submatrix e e := by
  classical
  apply inverse_eq
  rw [submatrix_mul_equiv, hp.mul_inverse, submatrix_one_equiv]

@[simp] lemma determinant_one [DecidableEq ι] : determinant (1 : Sq n ι) = 1 := by
  simp [determinant_eq, flat_one]

@[simp] lemma factor_one [DecidableEq ι] (a : ℝ) : factor a (1 : Sq n ι) = 1 := by
  simp [factor]

@[simp] lemma inverse_one [DecidableEq ι] : inverse (1 : Sq n ι) = 1 :=
  inverse_eq (one_mul _)

lemma continuous_determinant : Continuous (determinant (ι := ι) (n := n)) := by
  classical
  simp_rw [show determinant (ι := ι) (n := n) = _ from funext determinant_eq]
  exact Complex.continuous_re.comp continuous_flat.matrix_det

lemma continuousAt_factor (h : Pos D) (a : ℝ) : ContinuousAt (factor a) D :=
  continuous_determinant.continuousAt.rpow continuousAt_const (.inl h.det_pos.ne')

lemma continuousAt_inverse (h : Pos D) : ContinuousAt inverse D := by
  classical
  have hi : ContinuousAt (fun X => (flat X)⁻¹) D := by
    refine (continuousAt_matrix_inv _ ?_).comp continuous_flat.continuousAt
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h.flat.det_pos.ne'
  have hout := flatLinear.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp hi
  have he : (inverse : Sq n ι → _) = fun X => flat.symm ((flat X)⁻¹) := by
    funext X; apply flat.injective; rw [flat_inverse, Equiv.apply_symm_apply]
  rw [he]; exact hout

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
