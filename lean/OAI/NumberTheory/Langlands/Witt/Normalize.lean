module

public import OAI.NumberTheory.Langlands.Witt.Primitive
public import OAI.NumberTheory.Langlands.Witt.Bracket
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.Witt.PrimitiveResidue
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed

/-!
# Normalizing a primitive vector to standard form
-/

public section

namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands

open _root_.WittVector WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)

lemma primitive_of_sub_mem_bracket {ξ : A} {s : ℝ} (hs : 0 < s)
    (h : ξ - p ∈ bracket p K s) : Primitive ξ := by
  apply primitive_of_residue_eq_p
  rw [← sub_eq_zero,
    ← map_natCast (WittVector.map (unitBall.residue K)), ← map_sub]
  apply WittVector.ext_digit
  intro i
  rw [WittVector.map_digit, zero_digit, unitBall.residue_eq_zero]
  exact (mem_bracket.mp h i).norm_le.trans_lt
    ((pRad_strictAnti p hs).trans_eq (pRad_zero p))

/-- A primitive vector is associated to a standard `p - [q]` tag; the
comparison unit is normalized to 1 up through any depth where the vector
is `p`. -/
lemma Primitive.exists_normalize [CompleteSpace K] [IsAlgClosed K]
    {ξ : A} (hξ : Primitive ξ) :
    ∃ q : unitBall K, ∃ u : Aˣ, ‖q‖ = ‖ξ.coeff 0‖ ∧
      (p : A) - teichmuller p q = ξ * u ∧
      ∀ s, ξ - p ∈ bracket p K s →
        Deep p q s ∧ (u : A) - 1 ∈ bracket p K s := by
  obtain ⟨q, hq⟩ := Untilt.exists_eval_teichmuller hξ p
  have hnorm : ‖q‖ = ‖ξ.coeff 0‖ := by
    rw [← Untilt.norm_eval_teichmuller hξ, hq]
    exact Untilt.norm_p hξ
  have hd : ξ ∣ (p : A) - teichmuller p q := by
    rw [← Untilt.eval_eq_zero hξ, map_sub, map_natCast, hq, sub_self]
  obtain ⟨u, hu⟩ := hd
  have hu' : IsUnit u := by
    have hp := primitive_sub_teichmuller (p := p) (hnorm.trans_lt hξ.1)
    rw [hu] at hp
    exact hp.isUnit_right hξ.1
  refine ⟨q, hu'.unit, hnorm, hu, fun s hs => ?_⟩
  have hq' : Deep p q s := by
    rw [Deep, hnorm]
    have h := mem_bracket.mp hs 0
    rw [digit_zero_eq] at h
    change Deep p (constantCoeff (ξ - (p : A))) s at h
    rw [map_sub, map_natCast, CharP.cast_eq_zero, sub_zero] at h
    exact h
  refine ⟨hq', p_mul_mem_bracket.mp ?_⟩
  have eq : (p : A) * (u - 1) = -(teichmuller p q) - (ξ - p) * u := by
    rw [sub_mul, ← hu]
    ring
  change (p : A) * (u - 1) ∈ _
  rw [eq]
  exact sub_mem (neg_mem (teichmuller_mem_bracket.mpr hq')) (Ideal.mul_mem_right _ _ hs)

end OAI.NumberTheory.Langlands.Witt
