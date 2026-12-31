module

public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.Cuts.Coh
public import OAI.NumberTheory.Langlands.Price.IntegralSplit
public import OAI.NumberTheory.Langlands.Price.IntegralRead
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.Price.IntegralBasic

/-! # Degree-zero heart of an integer price -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.IsIntegral

open CategoryTheory Limits

variable {C : TriCat.{0}} {P : Price C} (h : P.IsIntegral)
include h

lemma pure_iHeart (X : P.heart (-1/2)) : P.Icc 0 0 X.1 := by
  have h₁ := h (-1) X.1 (P.high_mono X.2.1 (by norm_num))
  have h₂ := (h.low_iff (k := 0) (p := -1/2 + 1) (by norm_num) (by norm_num)).1 X.2.2
  norm_num at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma Z_iHeart (X : P.heart (-1/2)) : P.Z X.1 = P.mass X.1 := by
  rw [P.pure_Z (h.pure_iHeart X), ray_zero, mul_one]

lemma sine_iHeart (X : P.heart (-1/2)) : P.sine (-1/2) X = P.mass X.1 := by
  rw [sine_apply, h.Z_iHeart X, turnIm, show -(-1/2 : ℝ) = 1 / 2 by norm_num, ray_half]
  simp

lemma faithful_iHeart : (P.sine (-1/2)).Faithful :=
  fun X e => Mor.unheart_inj
    ((P.mass_eq_zero_iff.mp ((h.sine_iHeart X).symm.trans e)).eq_of_src _ _)

/-- Measurement on the degree-zero heart. Use `letI := h.iMeasured`. -/
@[instance_reducible]
def iMeasured (h : P.IsIntegral) : Measured (P.heart (-1/2)) where
  len := P.sine (-1/2)
  faithful := h.faithful_iHeart

lemma iMeasured_length (X : P.heart (-1/2)) :
    letI := h.iMeasured
    len _ X = P.mass X.1 :=
  h.sine_iHeart X

lemma iMeasured_zeroth :
    letI := h.iMeasured
    P.Zeroth (P.coh (-1/2)) := by
  let := h.iMeasured
  refine ⟨h, fun t => P.Hmap_exact (-1/2) t, fun X => ?_⟩
  change len _ (P.H (-1/2) X) = _
  rw [h.iMeasured_length]
  change P.mass (P.piece (-1/2) (-1/2+1) X) = _
  rw [P.mass_piece (by norm_num), P.mass_piece (by norm_num),
      h.mass_lower_eq (p := -1/2+1) (k := 0) (by norm_num) (by norm_num),
      h.mass_lower_eq (p := -1/2) (k := -1) (by norm_num) (by norm_num)]
  norm_num

end OAI.NumberTheory.Langlands.Price.IsIntegral
