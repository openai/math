module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# Endgame of width obstruction: abstract energy increment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Endgame

variable {H R : ℝ}

/-- Pointwise combination of the energy cap and charge estimates to remove the distance.
`l`: length of history of reveals so far, `W`: initial width, `A`: total charge earned
on all rows. RHS errors will be small enough in expectation (control of second moments). -/
lemma combine {E d V σ M l W A : ℝ}
    (hh : 16 ≤ H) (hr : 0 ≤ R) (hv : 0 ≤ V) (hl : 0 ≤ l)
    (cap : E + d ^ 2 / 2 ≤ (√V + |σ|) * (√R + d))
    (charge : H ^ 6 * √R * (W - 2 * H * (2 * √l + d)) ≤ A + 2 * M * (√R + d)) :
    let err := H ^ 4 * R + 8 * H ^ 24 * (V + σ ^ 2 + M ^ 2)
    4 * H ^ 12 * E ≤ err ∧
    H ^ 6 * √R * W + 4 * H ^ 12 * (E - l) ≤ A + err := by
  dsimp
  have hp : 0 < H := by linarith
  have val : 4 * H ^ 12 * E + 2 * H ^ 12 * d ^ 2 ≤
      2 * (R + d ^ 2) + 8 * H ^ 24 * (V + σ ^ 2) := by
    linear_combination
      4 * H ^ 12 * cap + sq_nonneg (√R - 2 * H ^ 12 * √V) +
      sq_nonneg (√R - 2 * H ^ 12 * |σ|) +
      sq_nonneg (d - 2 * H ^ 12 * √V) +
      sq_nonneg (d - 2 * H ^ 12 * |σ|) + 2 * Real.sq_sqrt hr +
      8 * H ^ 24 * (Real.sq_sqrt hv + sq_abs σ)
  have h12 : 3 ≤ H ^ 12 := by
    calc (3 : ℝ) ≤ 16 ^ 12 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hh _
  have h24 : 2 ≤ 8 * H ^ 24 := by
    linarith [one_le_pow₀ (show 1 ≤ H by linarith) (n := 24)]
  have h4 : 3 + 2 * H ^ 2 ≤ H ^ 4 := by
    nlinarith only [show 16 ≤ H^2 by nlinarith only [hh]]
  constructor
  · have h1 : 2 ≤ 2 * H ^ 12 := by linarith only [h12]
    have h2 : 2 ≤ H ^ 4 := by linarith only [h4, sq_nonneg H]
    have h3 : 0 ≤ 8 * H ^ 24 * M ^ 2 := by positivity
    linear_combination val + d ^ 2 * h1 + R * h2 + h3
  · linear_combination
      val + charge + sq_nonneg (H * √R - H ^ 6 * d) +
      sq_nonneg (H * √R - 2 * H ^ 6 * √l) +
      sq_nonneg (√R - M) + sq_nonneg (d - M) +
      (2 * H ^ 2 + 1) * Real.sq_sqrt hr + 4 * H ^ 12 * Real.sq_sqrt hl +
      d ^ 2 * h12 + R * h4 + M ^ 2 * h24


open Filter

variable {I Hist B : Type*} [Fintype I]

/-- Energy increment argument after averaging, in a form allowing a battery (`B`) to be
larger and larger; at each history, only need the inequality paying for the next charge
*eventually* in `B`, via finite backward induction.
`E`: average energy. `a`: average charge per row `i`. -/
lemma increment (hh : 16 ≤ H) (hr : R = Fintype.card I) (hr0 : 0 < R)
    (W : ℝ) (F : Filter B) [F.NeBot]
    (len : Hist → ℕ) (start : Hist) (next : Hist → I → Bool → Hist)
    (hstart : len start = 0) (hnext : ∀ h i b, len (next h i b) = len h + 1)
    (E : B → Hist → ℝ) (a : B → Hist → I → ℝ)
    (init : ∀ b, 0 ≤ E b start)
    (bounds : ∀ b h,
      4 * H ^ 12 * E b h ≤ 2 * H ^ 4 * R ∧
      H ^ 6 * √R * W + 4 * H ^ 12 * (E b h - len h) ≤
        (∑ i, a b h i) + 2 * H ^ 4 * R)
    (pay : ∀ h i, ∀ᶠ b in F,
      2 * E b h + a b h i ≤ E b (next h i false) + E b (next h i true) + H ^ 4) :
    W < √R / H := by
  by_contra! hw
  have hp : 0 < H := by linarith only [hh]
  have w_big : 4 * H ^ 4 * R < H ^ 6 * √R * W := by
    have h4 : 4 < H := by linarith only [hh]
    linear_combination
      H ^ 4 * R * h4 + H ^ 5 * √R * (div_le_iff₀ hp).mp hw -
      H ^ 5 * Real.sq_sqrt hr0.le
  have hp' : 0 < 4 * H ^ 12 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * H ^ 4 * R / (4 * H ^ 12))
  have aux (n : ℕ) (h : Hist) (hn : N ≤ len h + n) : ∀ᶠ b in F, E b h < len h := by
    induction n generalizing h with
    | zero =>
      refine Eventually.of_forall fun b ↦ ?_
      have hhN : (N : ℝ) ≤ len h := by exact_mod_cast show N ≤ len h from hn
      apply lt_of_lt_of_le _ hhN
      rw [← mul_lt_mul_iff_right₀ hp']
      exact lt_of_le_of_lt (bounds b h).1 ((div_lt_iff₀' hp').mp hN)
    | succ n ih =>
      have ih' (i : I) (s : Bool) : ∀ᶠ b in F, E b (next h i s) < (len h : ℝ) + 1 := by
        simpa only [hnext, Nat.cast_add, Nat.cast_one] using ih (next h i s) (by rw [hnext]; omega)
      filter_upwards [eventually_all.mpr (pay h),
        eventually_all.mpr (fun i ↦ eventually_all.mpr (ih' i))] with b hpay he
      by_contra! hb
      have hp4 : 2 ≤ H ^ 4 := le_trans (by norm_num : (2 : ℝ) ≤ 16 ^ 4)
        (pow_le_pow_left₀ (by norm_num) hh _)
      have ha : ∑ i, a b h i ≤ R * (2 * H ^ 4) := calc
        _ ≤ ∑ _ : I, 2 * H ^ 4 := Finset.sum_le_sum fun i _ ↦ by
          linarith only [hpay i, he i true, he i false, hb, hp4]
        _ = _ := by simp [hr]
      linarith only [ha, w_big, (bounds b h).2, mul_le_mul_of_nonneg_left hb hp'.le]
  obtain ⟨b,hb⟩ := (aux N start (by omega)).exists
  rw [hstart, Nat.cast_zero] at hb
  exact hb.not_ge (init b)

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Endgame
