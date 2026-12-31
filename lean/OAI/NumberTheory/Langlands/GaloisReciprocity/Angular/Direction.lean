module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMPoint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Orth

/-!
# Bounds at points
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open scoped ComplexConjugate

variable {d r N n : ℕ} {ω : Tone d r} {L : ℝ} {p : Packet N d}

lemma bd_unit_inv (L : ℝ) [Huge L n] {x : ℝ} (h : |x| ≤ 1 / (n : ℝ)^2) :
    BD L (-2000) (n * x) := by
  have hn := huge_pos L n
  rw [BD, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
  exact le_trans (mul_le_mul_of_nonneg_left h hn.le)
    (by rw [show (n : ℝ) * (1 / (n:ℝ)^2) = (n:ℝ)⁻¹ by field_simp]; exact (huge_inv L n).to_le)

lemma bd_unit_inv' (L : ℝ) [Huge L n] {x : ℂ} (h : ‖x‖ ≤ 1 / (n : ℝ)^2) :
    BD L (-2000) (n * x) := by
  have h' := bd_unit_inv L (x := ‖x‖) (by simpa using h)
  rw [BD, norm_mul, Complex.norm_natCast]
  exact h'.to_le

lemma cost_of_exp {E : Type*} [Norm E] {x : E} (h : ‖x‖ ≤ Real.exp L) : BD L 1 x := by
  rwa [BD, cost_one]

lemma Tone.Bounded.bd (h : ω.Bounded L) (l i) :
    BD L 1 (ω l i) :=
  cost_of_exp (h ..)

namespace Packet.Bounded

variable (h : p.Bounded L)
include h

lemma alpha (l) : BD L 1 (p.α l) :=
  cost_of_exp (h.norm _)

lemma alpha_inv (l) : BD L 1 (p.α l)⁻¹ :=
  cost_of_exp (h.inv _)

lemma bdA (hd : (d : ℝ) ≤ Real.exp L) (hω : ω.Bounded L) (i) :
    BD L 3 (p.A ω i) :=
  BD.sum_fin hd fun l => ((h.alpha l).mul (hω.bd l i)).re

lemma bdB (hd : (d : ℝ) ≤ Real.exp L) (hω : ω.Bounded L) (i) :
    BD L 3 (p.B ω i) :=
  BD.sum_fin hd fun l => ((h.alpha_inv l).mul (hω.bd l i).conj_bd).re

end Packet.Bounded

lemma Rotates.target [Tall L] [Huge L n] {U : Vec r → Vec r} {a b : Vec r}
    (h : Rotates n U a b) (hr : (r : ℝ) ≤ Real.exp L)
    (ha : ∀ i, BD L 3 (a i)) (i) :
    BD L 5 (b i) := by
  have h₁ : BD L 4 (U a i) :=
    (abs_le_len _ _).trans (by rw [h.orth.len_eq]; exact len_bd hr ha)
  have h₂ := h₁.sub ((huge_inv L n).mul (bd_unit_inv L (h.approx i)))
  have hn := huge_pos L n
  exact h₂.imp (by field_simp; ring)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
