module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A coordinate description of a cocharacter

We work with the convention: basis vectors are **columns**, and represent
a weighted basis simply as a pair of a weight vector and a GL element.
`weightedBasisHom` gives the corresponding cocharacter (conjugate of a diagonal).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- A diagonal cocharacter. -/
def weightDiag (w : n → ℤ) : Rˣ →* GL n R :=
  ((diagonalRingHom n R).toMonoidHom.comp
    { toFun := fun x i => (x ^ w i).val
      map_one' := by ext i; simp
      map_mul' := fun x y => by ext i; simp [mul_zpow] }).toHomUnits

/-- Cocharacter in a given weighted basis. -/
def weightedBasisHom (w : n → ℤ) (b : GL n R) : Rˣ →* GL n R :=
  (MulAut.conj b).toMonoidHom.comp (weightDiag w)

variable (w : n → ℤ) (b : GL n R) (x : Rˣ)

lemma weightDiag_val :
    (weightDiag w x).val = diagonal (fun i => (x ^ w i).val) := rfl

lemma weightedBasisHom_apply :
    weightedBasisHom w b x = b * weightDiag w x * b⁻¹ := rfl

lemma map_weightDiag {S : Type*} [CommRing S] (σ : R →+* S) :
    GeneralLinearGroup.map σ (weightDiag w x) =
      weightDiag w (Units.map σ.toMonoidHom x) := by
  ext i j
  change σ ((weightDiag w x).val i j) = _
  rw [weightDiag_val, weightDiag_val, diagonal_apply, diagonal_apply, ← map_zpow]
  split_ifs
  · rfl
  · exact map_zero σ

lemma map_weightedBasisHom {S : Type*} [CommRing S] (σ : R →+* S) :
    GeneralLinearGroup.map σ (weightedBasisHom w b x) =
      weightedBasisHom w (GeneralLinearGroup.map σ b) (Units.map σ.toMonoidHom x) := by
  rw [weightedBasisHom_apply, weightedBasisHom_apply, map_mul, map_mul, map_weightDiag, map_inv]

lemma weightedBasisHom_mul (g : GL n R) :
    weightedBasisHom w (g * b) x = g * weightedBasisHom w b x * g⁻¹ := by
  simp [weightedBasisHom_apply, mul_assoc]

lemma det_weightDiag :
    (weightDiag w x).det = x ^ (∑ i, w i) := by
  have h (s : Finset n) : x ^ (∑ i ∈ s, w i) = ∏ i ∈ s, x ^ w i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
  ext
  change (weightDiag w x).val.det = _
  rw [weightDiag_val, det_diagonal, h, Units.coe_prod]

lemma det_weightedBasisHom :
    (weightedBasisHom w b x).det = x ^ (∑ i, w i) := by
  rw [weightedBasisHom_apply, map_mul, map_mul, det_weightDiag, map_inv, mul_comm b.det,
    mul_inv_cancel_right]

lemma eq_weightedBasisHom_iff (a : GL n R) :
    a = weightedBasisHom w b x ↔
      ∀ i, a.val *ᵥ b.val.col i = (x ^ w i).val • b.val.col i := by
  rw [weightedBasisHom_apply, ← mul_left_inj b, inv_mul_cancel_right, Units.ext_iff,
    Units.val_mul, Units.val_mul, weightDiag_val, ← Matrix.ext_iff, forall_comm]
  refine forall_congr' fun i => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [mul_diagonal, mul_comm (b.val j i)]
  rfl

lemma weightedBasisHom_mulVec_col (i : n) :
    (weightedBasisHom w b x).val *ᵥ b.val.col i =
      (x ^ w i).val • b.val.col i :=
  (eq_weightedBasisHom_iff w b x _).mp rfl i

end OAI.NumberTheory.Transcendence.Groups
