module
-- OAI.NumberTheory.EllipticRank: sparse legality.

public import OAI.NumberTheory.RankCircuits.Ramp.Decimal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

private theorem sum_cost {k n : ℕ} (x : Fin n → ℝ) (y : ℕ → ℝ) (w b : ℝ)
    (le : k ≤ n) (eq : w = b/2)
    (low : ∀ j : Fin n, j.val < k → x j = y j.val)
    (high : ∀ j : Fin n, k ≤ j.val → x j = 0) :
    ∑ j, x j * w = (∑ i ∈ Finset.range k, y i * b)/2 := by
  rw [Finset.sum_div]
  let f (i : ℕ) := if i < k then y i * b / 2 else 0
  calc
    _ = ∑ j : Fin n, f j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold f; split
      · rw [low j (by assumption),eq]; ring
      · rw [high j (by omega), zero_mul]
    _ = ∑ i ∈ Finset.range k, f i := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (Finset.sum_subset (Finset.range_mono le)
        (fun _ _ h => ite_eq_right (mt Finset.mem_range.mpr h))).symm
    _ = _ := Finset.sum_congr rfl fun _ h => ite_eq_left (Finset.mem_range.mp h)

variable {n : ℕˢ} (E : EC.Env)

private theorem price_digits {k : ℕˢ} {f g : HFin n ⟶ᵢ ℝˢ} {z : ℕˢ → ℝˢ}
    (l : ∀ i, z i = opack z i) (le : k ≤ n)
    (low : ∀ j, hval j < k → (temp (f j) - temp (g j))^2 = z (hval j))
    (hi : ∀ j, k ≤ hval j → (temp (f j) - temp (g j))^2 = 0) :
    screenCost (LetterDigit E) f g = digits E k z / 2 := by
  obtain ⟨z,rfl⟩ : IsInternal z := ⟨_,funext l⟩
  have eq : info (LetterDigit E) = bitMass E/2 := by
    rw [LetterDigit,info_zmod,radix_mass,← primeLog,bitMass]; ring
  standardize with le low hi eq
  rw [FMeasure.eval_count,show Fintype.ofFinite (Fin n) = Fin.fintype n from Subsingleton.elim ..]
  exact sum_cost _ _ _ _ le eq low hi

theorem price_stroke (p q : ℝˢ) :
    screenCost (LetterDigit E) (notch E n p) (notch E n q) = stroke E p q n / 2 := by
  unfold stroke; apply price_digits E (by intro; standardize; rfl) le_rfl
  · intro; rw [notch_val,notch_val]; intro; rfl
  · standardize; intro j h; exact (j.isLt.not_ge h).elim

theorem price_invoice (p : ℝˢ) :
    screenCost (LetterDigit E) (notch E n p) (maxHeat _) = invoice E p n / 2 := by
  unfold invoice; apply price_digits E (by intro; standardize; rfl) le_rfl
  · intro; rw [notch_val,temp_maxHeat, sub_sq_comm]; intro; rfl
  · standardize; intro j h; exact (j.isLt.not_ge h).elim

theorem price_head {p : ℝˢ} (hi : p ≤ n * bitMass E) :
    screenCost (LetterDigit E) (notch E n p) (heated (notch E n p))
      = invoice E p (length E p)/2 := by
  unfold invoice; apply price_digits E (by intro; standardize; rfl) (length_le E hi)
  · intro j h
    rw [heated_yes,notch_val,sub_sq_comm]
    · rfl
    · rwa [notch_val,sub_nonneg,← lt_length]
  · intro j h
    rw [heated_no,sub_self]; norm_num
    rwa [notch_val,sub_nonneg,← lt_length,not_lt]

theorem stroke_comm (p q : ℝˢ) : stroke E p q n = stroke E q p n := by
  unfold stroke; congr 1; funext; rw [sub_sq_comm]

private theorem stroke_estimate' {p q : ℝˢ} (lo : 3*W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*T) :
    |stroke E p q n - (p-q)^2| ≤ (p-q)^2/U^65 + 1 := by
  cash [stroke_upper E lo hi ord w, (draw_lower E lo hi ord w).trans (draw_le E ord n)]

theorem stroke_estimate {p q : ℝˢ}
    (lo : 3*W ≤ p) (hi : p ≤ n * bitMass E)
    (lo' : 3*W ≤ q) (hi' : q ≤ n * bitMass E)
    (w : |p-q| ≤ 4*T) :
    |stroke E p q n - (p-q)^2| ≤ (p-q)^2/U^65 + 1 := by
  rcases le_total q p with h|h
  · exact stroke_estimate' E lo hi h (by cash)
  · rw [stroke_comm,sub_sq_comm p q]
    exact stroke_estimate' E lo' hi' h (by cash)

end OAI.NumberTheory.RankCircuits.Ramp
