module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Naive height

For an algebraic number the height used for approximation is
the maximum absolute coefficient of the primitive integer version
of the minimal polynomial.
-/

@[expose] public section
noncomputable section
open Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

variable {K : Type*} [Field K] [CharZero K]

structure IsPrimitiveMinpoly (x : K) (P : ℤ[X]) : Prop where
  primitive : P.IsPrimitive
  lc_pos : 0 < P.leadingCoeff
  assoc : Associated (P.map (algebraMap ℤ ℚ)) (minpoly ℚ x)

variable {x : K} {P Q : ℤ[X]}

theorem exists_isPrimitiveMinpoly (hx : IsAlgebraic ℚ x) : ∃ P, IsPrimitiveMinpoly x P := by
  obtain ⟨b, hb, hb'⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ x)
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ x) = P at hb'
  have hP : Associated (P.map (algebraMap ℤ ℚ)) (minpoly ℚ x) := by
    rw [hb', ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul, mul_comm]
    apply associated_mul_unit_left
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb))).map C
  have hP0 : P ≠ 0 := by
    intro h
    exact hP.ne_zero_iff.mpr (minpoly.ne_zero hx.isIntegral) (by rw [h, Polynomial.map_zero])
  have hQ : Associated (P.primPart.map (algebraMap ℤ ℚ)) (minpoly ℚ x) := by
    refine .trans (.symm ?_) hP
    conv_lhs => rw [P.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C, mul_comm]
    apply associated_mul_unit_left
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0))).map C
  rcases (leadingCoeff_ne_zero.mpr P.isPrimitive_primPart.ne_zero).lt_or_gt with h | h
  · exact ⟨-P.primPart, fun a ha ↦ P.isPrimitive_primPart a (dvd_neg.mp ha),
      by rwa [leadingCoeff_neg, neg_pos], by rw [Polynomial.map_neg]; exact hQ.neg_left⟩
  · exact ⟨P.primPart, P.isPrimitive_primPart, h, hQ⟩

theorem IsPrimitiveMinpoly.unique (hp : IsPrimitiveMinpoly x P)
    (hq : IsPrimitiveMinpoly x Q) : P = Q := by
  have hm := hp.assoc.trans hq.assoc.symm
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P Q hp.primitive).mpr hm.dvd)
    ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q P hq.primitive).mpr hm.symm.dvd)
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hau] at hu
  rcases Int.isUnit_iff.mp ha with rfl | rfl
  · simpa using hu
  · exact ((by simpa [← hu] using hq.lc_pos : P.leadingCoeff < 0).asymm hp.lc_pos).elim

open Classical in
/-- The primitive integral minimal polynomial of an algebraic number,
normalized to have positive leading coefficient. -/
def primitiveMinpoly (x : K) : ℤ[X] :=
  if hx : IsAlgebraic ℚ x then (exists_isPrimitiveMinpoly hx).choose else 0

theorem primitiveMinpoly_spec (hx : IsAlgebraic ℚ x) :
    IsPrimitiveMinpoly x (primitiveMinpoly x) := by
  rw [primitiveMinpoly, dite_eq_left hx]
  exact (exists_isPrimitiveMinpoly hx).choose_spec

/-- Naive height (not logarithmic). -/
def naiveHeight (x : K) : ℝ := (primitiveMinpoly x).supNorm

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
