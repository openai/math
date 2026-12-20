module

public import OAI.NumberTheory.ShaAV.MX.Sizes
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Taylor.Weight

/-!
# Hilbert dimension versus packet slot count
-/

public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Filter


namespace DynData

variable {X : AV} (A : DynData X)

include A in lemma dim_pos : 0 < X.g := A.dim ▸ A.u.dim_pos
private lemma amplification (l : ℕ) :
    (1 + 24 / (A.T l : ℝ)) ^ X.g ≤ 1 + A.defect l := by
  rw [← A.dim]
  let x := 24 / (A.T l : ℝ)
  have hx : 0 ≤ 1 + x := by positivity
  apply le_trans <| pow_le_pow_left₀ hx
    (show 1 + x ≤ Real.exp x by rw [add_comm]; exact Real.add_one_le_exp _) A.u.dim
  rw [← Real.exp_nat_mul]
  have h₁ : (A.u.dim : ℝ) * x ≤ A.defect l / 2 := by money
  refine le_trans (Real.exp_le_exp.mpr h₁) ?_
  refine le_trans (Real.exp_bound_div_one_sub_of_interval (by money) (by money)) ?_
  rw [div_le_iff₀ (by money : 0 < 1 - A.defect l / 2)]
  nlinarith only [A.defect_pos l, show A.defect l ≤ 1 by money]

private lemma lower_choose (h g : ℕ) (hh : 1 ≤ h) :
    (h : ℝ)^g / g.factorial ≤ ((h-1+g).choose g : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  have he := Nat.ascFactorial_eq_factorial_mul_choose (h-1) g
  rw [Nat.sub_add_cancel hh] at he
  exact_mod_cast (he ▸ Nat.pow_succ_le_ascFactorial h g :
    h^g ≤ g.factorial * (h-1+g).choose g)

private lemma dim_aux [NNData] (l : ℕ) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4^l * (A.J l j + 10 * A.t l j),
        ((n + X.jetSlack + X.g).choose X.g : ℝ) ≤
          (1 + A.defect l) * ((4^l : ℝ)^X.g * ((A.H l j - 1 + X.g).choose X.g : ℝ)) := by
  have hT : (A.T l : ℝ) ≥ 100 := by money
  have hT' : A.T l ≥ 100 := by exact_mod_cast hT
  filter_upwards [
    (A.tendsto_t l).eventually (eventually_ge_atTop (X.jetSlack + X.g)),
    (A.tendsto_H l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  let b := 1 + 24 / (A.T l : ℝ)
  have rnat : n + X.jetSlack + X.g ≤ 4^l * (A.J l j + 11 * A.t l j) := by
    rw [Nat.add_assoc, show 11 * A.t l j = 10 * A.t l j + A.t l j by omega,
      ← Nat.add_assoc (A.J l j), Nat.mul_add]
    exact Nat.add_le_add hn (hj.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have rreal : ((n + X.jetSlack + X.g : ℕ) : ℝ) ≤
      4^l * (b * (A.H l j : ℝ)) := by
    apply le_trans (Nat.cast_le.mpr rnat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold J H
    push_cast [Nat.cast_sub (show 1 ≤ A.T l by omega),
      Nat.cast_sub (show 2 ≤ A.T l by omega)]
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold b
    have hT0 : (A.T l : ℝ) > 0 := by linarith only [hT]
    rw [one_add_div hT0.ne', div_mul_eq_mul_div, le_div_iff₀ hT0]
    nlinarith only [hT]
  apply le_trans (Nat.choose_le_pow_div _ _)
  apply le_trans <| div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) rreal X.g) (by positivity)
  rw [mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, mul_left_comm]
  have hd := A.defect_pos l
  gcongr
  · exact A.amplification l
  · exact lower_choose _ _ hj'

variable [NNData]

lemma card_idx (l j : ℕ) (hh : 1 ≤ A.H l j) :
    Fintype.card (A.idx l j) = X.e * (A.H l j - 1 + X.g).choose X.g := by
  rw [← Nat.card_eq_fintype_card]
  exact Taylor.card_idx_last A.dim_pos X.e_pos hh

private lemma idx_card_bound_aux (l j : ℕ)
    (hh : 1 ≤ A.H l j) :
    (Fintype.card (A.idx l j) : ℝ) ≤ X.e * A.rate l ^ X.g * (j : ℝ)^X.g := by
  have h : (A.H l j : ℝ) ≤ A.rate l * j := by
    rw [mul_comm]
    exact le_trans (Nat.cast_le.mpr <| A.H_le l j) (A.J_le l j)
  rw [A.card_idx l j hh, Nat.cast_mul, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (Nat.cast_le.mpr <| Nat.choose_add_le_add_one_pow _ _)
  rw [Nat.sub_add_cancel hh, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

lemma card_slot (l j : ℕ) :
    Fintype.card (A.Slot l j) = (4 ^ l)^X.g * Fintype.card (A.idx l j) := by
  unfold Slot
  rw [Fintype.card_prod, GridV.card, pow_mul, pow_right_comm 2 l 2, A.dim]
  rfl

lemma card_idx_bound (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (A.idx l j) : ℝ) ≤
      X.e * A.rate l ^ X.g * (j : ℝ)^X.g :=
  ((A.tendsto_H l).eventually (eventually_ge_atTop 1)).mono
    (fun _ h => idx_card_bound_aux A _ _ h)

/-- Log-rank negligible. -/
theorem card_slot_bound (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (A.Slot l j) : ℝ) ≤ Real.exp j := by
  let c : ℝ := (4 ^ l)^X.g * (X.e * A.rate l ^ X.g)
  have ht : ∀ᶠ j : ℕ in atTop, c ≤ Real.exp j / (j : ℝ)^X.g :=
    ((Real.tendsto_exp_div_pow_atTop X.g).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop c)
  filter_upwards [A.card_idx_bound l, eventually_gt_atTop 0, ht] with j hj hj0 he
  rw [card_slot, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [← mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp he

/-- Relative dimension estimate. Allows modest degree enlargement. -/
theorem dimension_bound [NNTheory] (l : ℕ) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4^l * (A.J l j + 10 * A.t l j),
        (Module.finrank ℂ (X.forms n) : ℝ) ≤
          (1 + A.defect l) * Fintype.card (A.Slot l j) := by
  filter_upwards [dim_aux A l,
    (A.tendsto_H l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  apply le_trans (Nat.cast_le.mpr <| X.hilbert_upper n)
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hj n hn) (by positivity))
  rw [card_slot, A.card_idx l j hj']
  push_cast
  exact le_of_eq (by ring)

end DynData
end SAV.MX
