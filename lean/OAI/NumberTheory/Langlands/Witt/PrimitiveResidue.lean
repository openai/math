module

public import OAI.NumberTheory.Langlands.Witt.Primitive
public import OAI.NumberTheory.Langlands.BallField

import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Primitivity via reduction to the residue field
-/

public section

namespace OAI.NumberTheory.Langlands.Witt

open _root_.WittVector WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]

local notation "A" => WittVector p (unitBall K)

lemma primitive_iff_residue (x : A) :
    Primitive x ↔
      (WittVector.map (unitBall.residue K) x).coeff 0 = 0 ∧
      (WittVector.map (unitBall.residue K) x).coeff 1 ≠ 0 := by
  simp only [Primitive, map_coeff, ne_eq, unitBall.residue_eq_zero, not_lt]
  rw [le_antisymm_iff, and_iff_right (unitBall.norm_le_one _)]

variable [CharP K p]

lemma primitive_of_residue_eq_p {x : A}
    (h : WittVector.map (unitBall.residue K) x = p) : Primitive x := by
  rw [primitive_iff_residue, h, coeff_p_zero, coeff_p_one]
  exact ⟨rfl, one_ne_zero⟩

lemma primitive_sub_teichmuller {q : unitBall K} (hq : ‖q‖ < 1) :
    Primitive ((p : A) - teichmuller p q) := by
  apply primitive_of_residue_eq_p
  rw [map_sub, map_natCast, map_teichmuller, unitBall.residue_eq_zero.mpr hq,
    teichmuller_zero, sub_zero]

lemma Primitive.isUnit_of_p_mul {x : A} (h : Primitive ((p : A) * x)) : IsUnit x := by
  rw [primitive_iff_residue, map_mul, map_natCast, mul_comm] at h
  have hz := h.2
  rw [show 1 = 0 + 1 from rfl, mul_charP_coeff_succ, map_coeff] at hz
  rw [isUnit_iff_coeff_zero, unitBall.isUnit_iff]
  apply (unitBall.norm_le_one _).antisymm
  by_contra! he
  exact hz (by rw [unitBall.residue_eq_zero.mpr he, zero_pow (Fact.out : p.Prime).ne_zero])

variable [PerfectRing K p]

lemma Primitive.isUnit_right {x y : A} (h : Primitive (x * y)) (hx : ‖x.coeff 0‖ < 1) :
    IsUnit y := by
  have hd : (p : A) ∣ x - teichmuller p (x.coeff 0) := by
    simpa [digit_zero_eq] using dvd_sub_sum x 1
  obtain ⟨z, hz⟩ := hd
  apply isUnit_of_mul_isUnit_right (x := z)
  apply Primitive.isUnit_of_p_mul
  rw [← mul_assoc, ← hz, primitive_iff_residue, map_mul, map_sub, map_teichmuller,
    unitBall.residue_eq_zero.mpr hx, teichmuller_zero, sub_zero, ← map_mul]
  exact (primitive_iff_residue _).mp h

end OAI.NumberTheory.Langlands.Witt
