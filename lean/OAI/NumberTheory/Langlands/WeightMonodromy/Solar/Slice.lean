module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade

/-!
# Halving sensors

The elementary numeric part of the solar disk fee estimate. We can partition
any permitted interval into short ones, and the effective width of each piece
is bounded below by a fixed fraction of the truncated width. Thus logarithmic
overhead remains logarithmic in the truncated width of the whole interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Real Analysis.Langlands.Square

structure Slice where
  a : ℝ
  b : ℝ
  lt : a < b
  span : b - a ≤ 1/5

namespace Slice

variable (s : Slice)

def w : ℝ := exp (s.b - s.a) - 1

lemma span_le : s.b - s.a ≤ s.w := by
  unfold w
  linarith [add_one_le_exp (s.b - s.a)]

lemma w_pos : 0 < s.w := (sub_pos.mpr s.lt).trans_le s.span_le

lemma w_le : s.w ≤ 1 / 4 := by
  unfold w
  have e := exp_bound_div_one_sub_of_interval (x := 1 / 5) (by norm_num) (by norm_num)
  linarith [exp_le_exp.mpr s.span]

def blade (n : ℕ) (f : Face) : Blade where
  face := f
  a := exp (-s.b)
  w := s.w
  n := n + 1
  a_pos := exp_pos _
  w_pos := s.w_pos
  w_le := s.w_le
  n_ge := by simp

lemma blade_c (n : ℕ) (f : Face) : (s.blade n f).c = exp (-s.a) := by
  change exp (-s.b) * (1 + (exp (s.b - s.a) - 1)) = _
  rw [add_sub_cancel, ← exp_add]
  congr 1
  ring

lemma ratio_w : s.w / exp (-s.b) = (1 + s.w) * (exp s.b - exp s.a) := by
  rw [exp_neg, div_inv_eq_mul]
  unfold w
  rw [add_sub_cancel, mul_sub, ← exp_add (s.b - s.a) s.a, sub_add_cancel]
  ring

lemma margin {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (h : d / 10 ≤ s.b - s.a) :
    log (2 / s.w) ≤ 3 * log (4 / d) := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← log_pow]
  refine log_le_log (div_pos (by norm_num) s.w_pos) ?_
  calc
    _ ≤ 20 / d := by
      rw [div_le_div_iff₀ s.w_pos hd]
      linarith [s.span_le]
    _ ≤ 4 / d * 4 * 4 := by field_simp; norm_num
    _ ≤ (4 / d) ^ 3 := by
      have : 4 ≤ 4 / d := by rw [le_div_iff₀ hd]; linarith
      rw [pow_succ, sq]
      gcongr

/-- Absorb blade overheads and the pad house slack (+2). -/
lemma absorb (L : ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (h : d / 10 ≤ s.b - s.a) :
    (L + 2) * (exp s.b - exp s.a) +
      4 * (60000 * log (2 / s.w) * (s.w / exp (-s.b))) ≤
    (L + 10 ^ 7 * log (4 / d)) * (exp s.b - exp s.a) := by
  rw [s.ratio_w]

  have hl : 1 / 2 ≤ log (4 / d) := by
    rw [← exp_le_exp, exp_log (by positivity)]
    calc
      _ ≤ _ := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ 4 / d := by rw [le_div_iff₀ hd]; linarith
  calc
    _ = (L + 2 + log (2 / s.w) * (1 + s.w) * 240000) *
        (exp s.b - exp s.a) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (exp_le_exp.mpr s.lt.le))
      have h1 : log (2 / s.w) * (1 + s.w) ≤ 3 * log (4/d) * (1 + 1/4) :=
        mul_le_mul (s.margin hd hd' h) (by linarith [s.w_le]) (by linarith [s.w_pos])
          (by linarith)
      linarith

lemma halving (P : ℝ → ℝ → Prop) {a b : ℝ} (hab : a < b)
    (base : ∀ s : Slice, a ≤ s.a → s.b ≤ b →
      min 1 (b - a) / 10 ≤ s.b - s.a → P s.a s.b)
    (step : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b →
      P x y → P y z → P x z) :
    P a b := by
  have small := min_le_left 1 (b-a)
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * (b - a))
  suffices ∀ x z, a ≤ x → x < z → z ≤ b →
      min 1 (b-a) / 10 ≤ z - x → 10 * (z - x) < n → P x z from
    this a b le_rfl hab le_rfl (by linarith [min_le_right 1 (b-a)]) hn
  clear hn
  induction n with
  | zero =>
    intro x z _ hxz _ _ small
    norm_num at small
    linarith
  | succ n ih =>
    intro x z hx hxz hz lower upper
    push_cast at upper
    by_cases h : z - x ≤ 1/5
    · exact base ⟨x, z, hxz, h⟩ hx hz lower
    · let y := (x+z)/2
      have mid : y = (x+z)/2 := rfl
      have hxy : x < y := by linarith
      have hyz : y < z := by linarith
      exact step _ y _ hx hxy hyz hz
        (ih x y hx hxy (hyz.le.trans hz) (by linarith) (by linarith))
        (ih y z (hx.trans hxy.le) hyz hz (by linarith) (by linarith))

end Slice

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
