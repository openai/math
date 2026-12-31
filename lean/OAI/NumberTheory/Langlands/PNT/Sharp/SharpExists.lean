module

public import OAI.NumberTheory.Langlands.PNT.Sharp.SharpWindows
import OAI.NumberTheory.Langlands.PNT.Rate

/-! Existence in sharp windows. -/

public section
namespace OAI.NumberTheory.Langlands.PNT.Sharp
open Real Set

variable {ι : Type} {S : Size ι} {w : ι → ℝ} {C a b d : ℝ}

theorem exists_mem (h : Sharp S w d C)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 158 * C * exp (-a/2) * (1+a)^2 < (b-a) * d) :
    ∃ i, S.L i ∈ Ioo a b ∧ 0 < w i := by
  have hm : 0 < S.mass w (Ioo a b) := by
    have he := (h.mass (.Ioo hab) ha).trans_lt hx
    rw [smul_eq_mul, Real.norm_eq_abs, abs_lt] at he
    linarith only [he.1]
  by_contra! hn
  refine hm.not_ge (Finset.sum_nonpos fun i hi => ?_)
  have hm' := (S.mem_window bddAbove_Ioo).mp hi
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (S.L_pos _).le (S.pos _).le) (hn i hm')

/-- A simple sufficient bound for targets of reciprocal density. -/
theorem exists_mem_easy (h : Sharp S w d⁻¹ C) (hd : 0 < d)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 10112 * C * d < exp (a/4) * (b-a)) :
    ∃ i, S.L i ∈ Ioo a b ∧ 0 < w i := by
  apply h.exists_mem ha hab
  rw [mul_assoc]
  have hc := h.nonneg
  apply (mul_le_mul_of_nonneg_left (Rate.sharp_le 1 ha) (by positivity : 0 ≤ 158*C)).trans_lt
  rw [neg_div, exp_neg]
  field_simp
  linarith only [hx]

end OAI.NumberTheory.Langlands.PNT.Sharp
