module

public import OAI.NumberTheory.Langlands.Jensen.Power.Deck.PowerCurve
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
import OAI.NumberTheory.Langlands.Jensen.ExpBound.ExpEstimates
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# From one-letter estimates to the exponential error rate
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen.Power

open Geometry.Langlands

open Rack

variable {c M B d : ℝ} {k : ℕ}

structure Rates (k : ℕ) (d c M B : ℝ) : Prop where
  c_pos : 0 < c
  m_ge : 1 ≤ M
  b_ge : 0 ≤ B
  rate : 2 * M^k ≤ min c 1 * Real.exp (c * (d - k*B))

lemma exists_large (k : ℕ) (hc : 0 < c) (hm : 1 ≤ M) (hb : 0 ≤ B) :
    ∃ d > 0, Rates k d c M B := by
  let T := 2 * M^k / min c 1
  have ht : 0 < T := by unfold T; positivity
  refine ⟨T / c + k * B, by positivity, hc, hm, hb, ?_⟩
  rw [add_sub_cancel_right, mul_div_cancel₀ _ hc.ne', ← div_le_iff₀' (by positivity)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp T)

lemma exists_small (k : ℕ) (hd : 0 < d) :
    ∃ c, Rates k d c 2 0 := by
  let T : ℝ := 2 * 2^k
  let c := max 1 (T/d)

  have hc : 1 ≤ c := le_max_left ..
  refine ⟨c, by positivity, by norm_num, le_rfl, ?_⟩
  rw [min_eq_right hc, one_mul, mul_zero, sub_zero]
  exact ((div_le_iff₀ hd).mp (show T/d ≤ c from le_max_right ..)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma decay (hr : Rates k d c M B) {m n : ℕ} (hn : 0 < n) (hm : m ≤ k * n)
    {s : ℝ} (hs : n * (d - k*B) ≤ s) :
    M^m ≤ (c * Real.exp (c*s)) * (2^n)⁻¹ := by
  have hc := hr.c_pos
  have hM := hr.m_ge
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm (M^m)]
  calc
    _ ≤ (2 * M^k) ^ n := by
      rw [mul_pow, ← pow_mul]
      gcongr
    _ ≤ (min c 1 * Real.exp (c * (d - k*B))) ^ n := by
      exact pow_le_pow_left₀ (by positivity) hr.rate n
    _ ≤ _ := by
      have hmc : (min c 1)^n ≤ c := by
        obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [pow_succ]
        exact (mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (by positivity) (min_le_right ..))).trans (min_le_left ..)
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm (n : ℝ) c]
      gcongr

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {K : Type*} {D : Deck S K} {z y : K}

private lemma exp_phrase (hc : 0 ≤ c) (hs : S.Convolution)
    (hl : ∀ {A} {a}, a ∈ D.letters A → ExpBound (displacement (a z) (a y)) c M)
    {m} {w : K → S A} (hw : D.Phrase m w) :
    ExpBound (displacement (w z) (w y)) c (M^m) := by
  induction hw with
  | letter h => rw [pow_one]; exact hl h
  | mul _ _ ih ik => rw [hs, pow_add]; exact ih.conv_bound ik hc

private lemma tune
    (ht : ∀ h ∈ D.tones, |h y - h z| ≤ B)
    {l h} (hh : D.Tune l h) :
    |h y - h z| ≤ l * B := by
  induction hh with
  | zero => simp
  | tone h => simpa using ht _ h
  | add _ _ ih ik =>
    rw [add_sub_add_comm, Nat.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add ih ik)

private lemma gap_cost (i : Side) (x y : S A) (a b u : ℝ) :
    i.gap (shift (shift x a) (-(i.orient u))) (shift y b) =
      i.gap (shift x (-(i.orient (u - i.orient (a-b))))) y := by
  cases i
  · simp only [Side.pos_gap, Side.pos_orient]
    rw [gap_shift_right, shift_shift, shift_shift]
    ring_nf
  · simp only [Side.neg_gap, Side.neg_orient]
    rw [gap_shift_left, shift_shift, shift_shift]
    ring_nf

lemma Rates.near (hr : Rates k d c M B) (hs : S.Convolution)
    (hl : ∀ {A} {a}, a ∈ D.letters A → ExpBound (displacement (a z) (a y)) c M)
    (ht : ∀ h ∈ D.tones, |h y - h z| ≤ B) (i : Side) :
    D.Near i k d z y := by
  intro n hn l h hle hh A w hw
  have hc := hr.c_pos
  obtain ⟨m, hm, hmw⟩ :
      ∃ m ≤ k*n, ExpBound (displacement (w z) (w y)) c (M^m) := by
    rcases hw with rfl | ⟨m,hm,hw⟩
    · refine ⟨0,Nat.zero_le _, ?_⟩
      simp [displacement_self, ExpBound]
      exact MeasureTheory.integrable_dirac (by simp)
    · exact ⟨m,hm, exp_phrase hc.le hs hl hw⟩
  have he := (tune ht hh).trans (mul_le_mul_of_nonneg_right
    (show (l : ℝ) ≤ (k : ℝ) * n by exact_mod_cast hle) hr.b_ge)
  let s := n*d - i.orient (h y - h z)
  have hle' : n * (d - k*B) ≤ s := by
    rcases abs_le.mp he with ⟨_,_⟩
    cases i <;> simp only [s, Side.neg_orient, Side.pos_orient] <;> linarith
  rw [gap_cost]
  exact le_of_mul_le_mul_left ((hmw.exp_mul_gap hc.le i s).trans (decay hr hn hm hle'))
    (by positivity)

end OAI.NumberTheory.Langlands.Jensen.Power
