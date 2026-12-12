module

public import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic

/-!
# Lifting determinant-one matrices

Lift first after column operations making the (0,1) entry zero via Euclidean
algorithm; from there the diagonal entries are units and another operation
makes (0,1) equal to 1, so (1,0) can be recovered from determinant.
-/

open Matrix SpecialLinearGroup MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hs : Function.Surjective φ)

-- It suffices to lift after acting on the right by the image of some element.
private theorem lift_mul {A : SL(2, S)} (B : SL(2, R))
    (h : ∃ C, SpecialLinearGroup.map φ C = A * SpecialLinearGroup.map φ B) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * B⁻¹, by rw [map_mul, map_inv, hC, mul_inv_cancel_right]⟩

-- Lifting is easy when a fixed entry equals 1.
include hs in
private theorem lift_one (A : SL(2, S)) (hA : A 0 1 = 1) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨x, hx⟩ := hs (A 0 0)
  obtain ⟨y, hy⟩ := hs (A 1 1)
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, one_mul] at hdet
  refine ⟨⟨!![x, 1; x * y - 1, y], by simp⟩, ?_⟩
  ext i j
  change φ (!![x, 1; x * y - 1, y] i j) = _
  fin_cases i <;> fin_cases j <;> simp [hx, hy, hA, sub_eq_iff_eq_add.mpr
    (sub_eq_iff_eq_add'.mp hdet)]

include hs in
private theorem lift_zero (A : SL(2, S)) (hA : A 0 1 = 0) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨y, hy⟩ := hs (A 1 1)
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, zero_mul, sub_zero] at hdet
  apply lift_mul φ ⟨!![1, y; 0, 1], by simp⟩
  apply lift_one φ hs
  rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, zero_mul, add_zero]
  change A 0 0 * φ y = 1
  rw [hy, hdet]

public theorem SL2_surjective {T : Type*} [EuclideanDomain T]
    (f : T →+* S) (hf : Function.Surjective f) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin 2) f) := by
  intro A
  obtain ⟨y, hy⟩ := hf (A 0 1)
  induction y using (EuclideanDomain.r_wellFounded (R := T)).induction generalizing A with
  | h y ih =>
    by_cases he : y = 0
    · apply lift_zero f hf A
      rw [← hy, he, map_zero]
    obtain ⟨x, hx⟩ := hf (A 0 0)
    apply lift_mul f ⟨!![0, 1; -1, -(x / y)], by simp⟩
    apply ih (x % y) (EuclideanDomain.mod_lt _ he)
    rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change f (x % y) = A 0 0 * f 1 + A 0 1 * f (-(x / y))
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, hx, hy, map_one, map_neg, mul_one,
      mul_neg, sub_eq_add_neg]

public theorem SL2_surjective_mod (N : ℕ) :
    Function.Surjective
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) :=
  SL2_surjective _ (ZMod.ringHom_surjective _)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
