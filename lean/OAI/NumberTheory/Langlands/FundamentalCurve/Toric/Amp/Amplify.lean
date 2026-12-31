module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Scalar amplification estimates

Numerical part of the price argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Amp

def beta : ℝ := 1 / 10^40
def xi : ℝ := beta ^ 2 / 100
def eta : ℝ := xi / 100

lemma beta_pos : 0 < beta := by unfold beta; positivity
lemma xi_pos : 0 < xi := by unfold xi beta; positivity
lemma eta_pos : 0 < eta := by unfold eta xi beta; positivity
lemma beta_small : beta ≤ 0.01 := by norm_num [beta]
lemma xi_small : xi ≤ 0.01 := by norm_num [xi, beta]

lemma stride (P : ℝ → Prop) (a : ℝ) {d : ℝ} (hd : 0 < d)
    (base : ∀ x ≤ a, P x) (step : ∀ x, a < x → P (x - d) → P x) (x : ℝ) : P x := by
  obtain ⟨n, hn⟩ := Archimedean.arch (x - a) hd
  induction n generalizing x with
  | zero => exact base _ (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt x a with h | h
    · exact base _ h
    · rw [succ_nsmul] at hn
      exact step _ h (ih _ (by linarith))

/-- Intersection with an endpoint jet descends diagonally to shorter width,
decreasing price. Iterate. -/
lemma descend (hit : ℝ → ℝ → Prop) (W a : ℝ) (hW : 0 < W)
    (nonneg : ∀ w s, hit w s → 0 ≤ s)
    (step : ∀ w s, a + W < w → hit w s →
      hit (w - W / 8) (s - (1 - xi) * (W / 8))) :
    ∀ w s, hit w s → (1 - xi) * (w - a - W) ≤ s := by
  refine stride _ (a + W) (show 0 < W / 8 by positivity) ?_ ?_
  · intro w hw s h
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith [xi_small]) (by linarith))
      (nonneg _ _ h)
  · intro w hw ih s h
    linarith [ih _ (step _ _ hw h)]

lemma rank_upper {W w r s : ℝ} (hW : 0 < W) (hw : 0 ≤ w) (hr : r ≤ w) (hs : 0 ≤ s)
    (desc : ∀ a, 0 ≤ a → a ≤ w → w < r + a → (1 - xi) * (w - a - W) ≤ s) :
    r ≤ s + (xi * w + 2 * W) := by
  have := mul_nonneg xi_pos.le hw
  rcases le_or_gt r W with h | h
  · linarith
  · linarith [desc (w - r + W) (by linarith) (by linarith) (by linarith),
      mul_nonneg xi_pos.le hW.le, mul_le_mul_of_nonneg_left hr xi_pos.le]

variable {w k : ℝ}

private lemma strikes (f : ℝ → ℝ) (hk : 0 < k)
    (step : ∀ t, 0 ≤ t → t ≤ w → ∀ s ≤ t, f t - f s ≤ (t - s) * (t + k))
    {a : ℝ} (ha : 0 ≤ a) (hw : a ≤ w) :
    f w - f a ≤ (w - a) * ((w + a) / 2 + 2 * k) := by
  refine stride (fun t => a ≤ t → t ≤ w →
    f t - f a ≤ (t - a) * ((t + a) / 2 + 2 * k)) (a + k) hk ?_ ?_ w hw le_rfl
  · intro t h hat ht
    exact (step t (ha.trans hat) ht _ hat).trans
      (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hat))

  · intro t h ih hat ht
    linarith [step t (ha.trans hat) ht (t - k) (by linarith),
      ih (by linarith) (by linarith), sq_nonneg k]

/-- A low-price prefix of substantial rank, from a call-payoff estimate.
The rank bound on the right derivative is from endpoint intersection.
Use degree with price of the whole object at strike w. -/
lemma rank_lower {W : ℝ} (hW : 1 ≤ W) (hw : 0 < w) (hl : W ≤ xi * w)
    (f rank : ℝ → ℝ) (total : w ^ 2 / 2 - w * eta ≤ f w)
    (zero : f 0 ≤ 0)
    (conv : ∀ t s, f t - f s ≤ (t - s) * rank t)
    (slope : ∀ t, 0 ≤ t → rank t ≤ t + (xi * w + 2 * W)) :
    beta / 10 * w ≤ rank (beta * w) := by
  have hp := mul_pos beta_pos hw
  have hw' : beta * w ≤ w := mul_le_of_le_one_left hw.le (by linarith [beta_small])
  have hk := mul_pos xi_pos hw
  have h := strikes f (show 0 < xi * w + 2 * W by linarith)
    (fun t ht _ s hs => (conv t s).trans
      (mul_le_mul_of_nonneg_left (slope t ht) (sub_nonneg.mpr hs))) hp.le hw'
  apply le_of_mul_le_mul_left _ hp
  have h1 : eta ≤ xi * w := by unfold eta; linarith [xi_small]
  have h2 : (w - beta * w) * (xi * w + 2 * W) ≤ w * (3 * (xi * w)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hw.le
  unfold xi at *
  linarith [conv (beta * w) 0, mul_le_mul_of_nonneg_left h1 hw.le, sq_nonneg (beta * w)]


/-- Choose a record-low price after subtracting a quarter of width,
under the cheapness constraint. The lower bound for the shorter factor
actually holds without that constraint. -/
lemma record (ok : ℝ → ℝ → Prop) {N : ℝ} (hN : 1 ≤ N)
    (pos : ∀ m b, 0 < m → ok m b → 0 ≤ b)
    (last : ok (4 * N) (beta * (4 * N))) :
    ∃ m b, 3 * N < m ∧ m ≤ 4 * N ∧ ok m b ∧ b ≤ beta * m ∧
      ∀ e, 1 ≤ e → e < m → ¬ ok (m - e) (b - e / 3) := by
  let S : Set ℝ := {x | ∃ m b, 0 < m ∧ m ≤ 4 * N ∧ ok m b ∧ b ≤ beta * m ∧ x = b - m / 4}
  have last' : beta * (4 * N) - (4 * N) / 4 ∈ S :=
    ⟨_, _, by linarith, le_rfl, last, le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨-N, ?_⟩
    rintro _ ⟨m, b, h, h', ho, -, rfl⟩
    linarith [pos _ _ h ho]
  obtain ⟨_, ⟨m, b, h, h', ho, hs, rfl⟩, hm⟩ :=
    exists_lt_of_csInf_lt ⟨_, last'⟩ (show sInf S < sInf S + 0.01 by linarith)
  refine ⟨m, b, ?_, h', ho, hs, ?_⟩
  · linarith [csInf_le hb last', pos _ _ h ho,
      mul_le_mul_of_nonneg_right beta_small (show 0 ≤ N by linarith)]
  · intro e he he' hk
    have : b - e / 3 - (m - e) / 4 ∈ S :=
      ⟨_, _, by linarith, by linarith, hk, by
        linarith [mul_le_mul_of_nonneg_right beta_small (show 0 ≤ e by linarith)], rfl⟩
    linarith [csInf_le hb this]

end Amp

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
