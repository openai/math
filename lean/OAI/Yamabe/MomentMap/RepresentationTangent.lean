module

public import OAI.Yamabe.MomentMap.Representation
public import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OAI

@[expose] public section

/-!
# Infinitesimal geometry of the regular spinor

This is part of the calibration argument in the companion paper.
Completing the square in the tangent Gram matrix separates B from H = A,C,D.
-/

namespace Yamabe.MomentMap

open Complex Finset
open scoped ComplexConjugate
noncomputable section

/-- Coordinates diagonalizing the Hermitian Gram matrix of the infinitesimal action. -/
def tangentCoords (T : LieCoordinates) : LieCoordinates
  | .inl (k, h) =>
      if k = 1 then T (.inl (k, h)) else if h = 0 then diagonalCoefficient T k - diagonalCoefficient T 1
      else if k = 0 then T (.inl (k, h)) else T (.inl (k, h)) + T (.inl (1, h))
  | .inr _ => circle T

def tangentWeight : Axis → ℝ
  | .inl (k, h) =>
      ![![1, 1/2, 1/2], ![1, 1/2, 3/2], ![1/4, 1/8, 1/8]] k h
  | .inr _ => 3/4

theorem root_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem root_four : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, root_sq]
  norm_num

set_option maxHeartbeats 4000000 in
/-- Exact Gram matrix, simultaneously for all complexified generators. -/
theorem tangent_gram (T U : LieCoordinates) :
    pairing (act T referenceVector) (act U referenceVector) =
      ∑ i, (tangentWeight i : ℂ) * conj (tangentCoords T i) * tangentCoords U i := by
  simp [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    act, doublet, triplet, referenceVector, regular, sign, kappa, tangentCoords, tangentWeight, map_ofNat, diagonalCoefficient, raise, lower]
  ring_nf
  simp only [root_sq, root_four]
  ring

set_option maxHeartbeats 4000000 in
/-- The complex orbit tangent is isotropic for the invariant alternating form. -/
theorem tangent_isotropic (T U : LieCoordinates) : omega (act T referenceVector)
    (act U referenceVector) = 0 := by
  simp [omega, J, pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    act, doublet, triplet, referenceVector, regular, sign, kappa, map_ofNat]
  ring

theorem pairing_self (v : CoefficientSpace) : pairing v v = (normSq v : ℂ) := by
  simp only [normSq, pairing, Complex.ofReal_sum, ← Complex.mul_conj]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem tangent_norm (T : LieCoordinates) :
    normSq (act T referenceVector) = ∑ i, tangentWeight i * (tangentCoords T i).normSq := by
  apply Complex.ofReal_injective
  rw [← pairing_self, tangent_gram]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.mul_conj]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem tangentWeight_pos (i : Axis) : 0 < tangentWeight i := by
  rcases i with ⟨k, h⟩ | ⟨⟩
  · fin_cases k <;> fin_cases h <;> first | exact zero_lt_one | exact div_pos (by norm_num) (by norm_num)
  · norm_num [tangentWeight]

theorem coords_zero (T : LieCoordinates) (h : ∀ i, tangentCoords T i = 0) : T = 0 := by
  have hz : diagonalCoefficient T 1 = 0 := h (.inl (1, 0))
  have hp : raise T 1 = 0 := h (.inl (1, 1))
  have hm : lower T 1 = 0 := h (.inl (1, 2))
  funext i
  specialize h i
  rcases i with ⟨k, l⟩ | ⟨⟩
  · fin_cases k <;> fin_cases l
    · exact (sub_eq_zero.mp h).trans hz
    · exact h
    · exact h
    · exact hz
    · exact hp
    · exact hm
    · exact (sub_eq_zero.mp h).trans hz
    · change raise T 2 + raise T 1 = 0 at h
      rw [hp, add_zero] at h
      exact h
    · change lower T 2 + lower T 1 = 0 at h
      rw [hm, add_zero] at h
      exact h
  · exact h

/-- Infinitesimal action, linear in the Lie algebra algebra argument. -/
def infinitesimal (v : CoefficientSpace) : LieCoordinates →ₗ[ℂ] CoefficientSpace where
  toFun T := act T v
  map_add' T U := by
    funext i
    rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [act, doublet, triplet, diagonalCoefficient, raise, lower, circle] <;> ring
  map_smul' z T := by
    funext i
    rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [act, doublet, triplet, diagonalCoefficient, raise, lower, circle] <;> ring

theorem star_injective : Function.Injective (infinitesimal referenceVector) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  change act T referenceVector = 0 at hT
  have hn := tangent_norm T
  rw [hT] at hn
  simp only [normSq, Pi.zero_apply, map_zero, sum_const_zero] at hn
  refine coords_zero T fun i => ?_
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (tangentWeight_pos i).le (Complex.normSq_nonneg _))).mp hn.symm i (mem_univ i)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (tangentWeight_pos i).ne')

/-- The orbit tangent is isotropic of complex dimension ten in dimension twenty. -/
theorem star_lagrangian :
    Module.finrank ℂ CoefficientSpace = 20 ∧ Module.finrank ℂ (infinitesimal referenceVector).range = 10 ∧
      ∀ x ∈ (infinitesimal referenceVector).range, ∀ y ∈ (infinitesimal referenceVector).range, omega x y = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [CoefficientSpace, Weight, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod]
  · rw [LinearMap.finrank_range_of_inj star_injective]
    simp [LieCoordinates, Axis, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod]
  · rintro _ ⟨T, rfl⟩ _ ⟨U, rfl⟩
    exact tangent_isotropic T U

/-- The tangent vector generated by the B direction with H projected out. -/
def horizontal (T : LieCoordinates) : LieCoordinates
  | .inl (k, h) =>
      if h = 0 then diagonalCoefficient T 1 else if k = 0 then 0
      else if k = 1 then T (.inl (1, h)) else -T (.inl (1, h))
  | .inr _ => 0

/-- The complexified A, C and D generators. -/
def inH (T : LieCoordinates) : Prop := diagonalCoefficient T 1 = 0 ∧ raise T 1 = 0 ∧ lower T 1 = 0

/-- The difference is in H. The horizontal representative is orthogonal
to both the H tangent and its quaternionic image. -/
theorem horizontal_projection (T : LieCoordinates) :
    inH (T - horizontal T) ∧ ∀ U, inH U →
      pairing (act U referenceVector) (act (horizontal T) referenceVector) = 0 ∧
      pairing (J (act U referenceVector)) (act (horizontal T) referenceVector) = 0 := by
  constructor
  · simp [inH, diagonalCoefficient, raise, lower, horizontal]
  · rintro U ⟨hz, hp, hm⟩
    refine ⟨?_, tangent_isotropic U (horizontal T)⟩
    rw [tangent_gram]
    simp only [diagonalCoefficient, raise, lower] at hz hp hm
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, tangentCoords,
      diagonalCoefficient, circle, horizontal, hz, hp, hm]

/-- On the orthonormal basis H, √2 E₊, √2 E₋ the weights become 1,1,3. -/
theorem horizontal_gram (T U : LieCoordinates) :
    pairing (act (horizontal T) referenceVector) (act (horizontal U) referenceVector) =
      conj (diagonalCoefficient T 1) * diagonalCoefficient U 1 + conj (raise T 1) * raise U 1 / 2 +
      3 * conj (lower T 1) * lower U 1 / 2 := by
  rw [tangent_gram]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, tangentCoords,
    tangentWeight, diagonalCoefficient, raise, lower, circle, horizontal]
  ring

/-- The projection of the B diagonal generator is the radial vector.
The horizontal generator is the grading (1,1,1,0). -/
theorem radial : act (horizontal (direction (.inl (1, 0)))) referenceVector = referenceVector := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [act, doublet, triplet, diagonalCoefficient, raise, lower, circle, horizontal, direction, referenceVector, regular]
  all_goals ring

end
end Yamabe.MomentMap

end

end OAI
