module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.ScoreForm

/-! # Exterior Hessian and trace test -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED Matrix
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] {P : Sq ι → ℂ} {G : Matrix ι ι ℂ} {β : ℝ}

variable (hp : Rect P) (h : FormPSD (H G β - hp.poly.hess 0))

def L (u : ι → ℂ) := bothRow u 0
def R (u : ι → ℂ) := bothRow 0 u

section
omit [Fintype ι]
private theorem colL0 (u : ι → ℂ) : col 0 (L u) = u := rfl
private theorem colL1 (u : ι → ℂ) : col 1 (L u) = 0 := rfl
private theorem colR0 (u : ι → ℂ) : col 0 (R u) = 0 := rfl
private theorem colR1 (u : ι → ℂ) : col 1 (R u) = u := rfl
end

attribute [local simp] colL0 colL1 colR0 colR1

include hp h

private theorem flat_diag (u : ι → ℂ) (V : Sq ι) :
    (H G β - hp.poly.hess 0) (dir (L u) (L u)) V = 0 := by
  apply h.flat (star_dir _ _)
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hp.hess, hp.dxy_repeat_left]
  simp [H_apply, off, ch_dir]

omit hp h [Fintype ι] in
private theorem L_add (u v : ι → ℂ) : L (u+v) = L u + L v := by
  funext ⟨i,j⟩; fin_cases j <;> simp [L,bothRow]

omit hp h [Fintype ι] in
private theorem L_smul (u : ι → ℂ) (a : ℂ) : L (a • u) = a • L u := by
  funext ⟨i,j⟩; fin_cases j <;> simp [L,bothRow]

private theorem flat (u v : ι → ℂ) (V : Sq ι) :
    hp.poly.hess 0 (dir (L u) (L v)) V = H G β (dir (L u) (L v)) V := by
  let f (a b : ι → ℂ) := (H G β - hp.poly.hess 0) (dir (L a) (L b)) V
  have skew (a b) : f a b + f b a = 0 := by
    have d := flat_diag hp h (a+b) V
    rw [L_add, dir_add_left,dir_add_right,dir_add_right,map_add,map_add,map_add,
      LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,flat_diag hp h,
      flat_diag hp h b, zero_add,add_zero] at d
    exact d
  have d : Complex.I * f u v + -Complex.I * f v u = 0 := by
    have d := skew (Complex.I • u) v
    unfold f at d
    rw [L_smul, dir_smul_left, dir_smul_right, map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply,Complex.conj_I] at d
    exact d
  apply Eq.symm
  apply sub_eq_zero.mp
  change f u v = 0
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination d/2 + Complex.I/2 * skew u v

private theorem pair_term (u v : ι → ℂ) :
    (H G β - hp.poly.hess 0) (dir (L u) (R u)) (star (dir (L v) (R v))) =
    (star v ⬝ᵥ G *ᵥ u)*(star u ⬝ᵥ G *ᵥ v) -
      β/2*(star u ⬝ᵥ G *ᵥ u)*(star v ⬝ᵥ G *ᵥ v) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, star_dir, hp.hess, hp.dxy_swap_right,
    Pi.neg_apply, ← hp.hess, flat hp h]
  simp [H_apply, off, ch_dir]
  ring

theorem trace_test {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → ι → ℂ)
    (hu : ∀ i j, star (u i) ⬝ᵥ G *ᵥ u j = if i = j then 1 else 0) :
    Fintype.card κ * β ≤ 2 := by
  have S := h.psd (∑ i, dir (L (u i)) (R (u i)))
  rw [map_sum, LinearMap.sum_apply, star_sum] at S
  simp_rw [map_sum, pair_term hp h, hu] at S
  simp [Finset.sum_sub_distrib] at S
  have t : 0 ≤ (Fintype.card κ : ℝ) -
      Fintype.card κ * (Fintype.card κ * (β / 2)) := by
    apply sub_nonneg.mpr
    exact_mod_cast S
  by_cases hm : (Fintype.card κ : ℝ) = 0
  · simp [hm]
  · apply le_of_mul_le_mul_left (a := (Fintype.card κ : ℝ)) _ (lt_of_le_of_ne (by positivity) (Ne.symm hm))
    linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
