module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Script
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Price calendars for arithmetic labels

For arithmetic ticks of price constant times `r^j`, the little calendar
starts its late slots shortly after the critical date, and the big one
starts after a delay linear in stage, copying it after advancing by
exactly the gap in Weil steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast

open Filter Topology

set_option autoImplicit false

structure Calendar where
  slot : ℕ → ℕ
  price : ℕ → ℝ
  price_nn (j) : 0 ≤ price j

structure Calendar.Valid (c : Calendar) (D t n slots : ℕ) (a : ℤ) (r H cap : ℝ) : Prop where
  late (d) : 2 * (D * Nat.log 2 t) ≤ c.slot d ∧ c.slot d ≤ t^2
  shift {d} : d ≤ slots → (c.slot d : ℤ) - c.slot 0 = a * d
  cover (j) : H * r^j ≤ c.price j * Real.exp (Real.sqrt n)
  cue : c.price (D * Nat.log 2 t) ≤ cap
  cost {d} : d ≤ slots → c.price (c.slot d) ≤ cap * (r ^ a)^d

variable {r H : ℝ}

private def price (H r : ℝ) (n j : ℕ) := H * r^j / Real.exp (Real.sqrt n)

private theorem price_shift (hr : 0 < r) (n : ℕ) {a : ℤ} {j k d : ℕ}
    (h : (k : ℤ) - j = a * d) :
    price H r n k = price H r n j * (r ^ a)^d := by
  have : r^k = r^j * (r^a)^d := by
    rw [← zpow_natCast r k, show (k : ℤ) = j + a * d by omega,
      zpow_add₀ hr.ne', zpow_mul, zpow_natCast, zpow_natCast]
  unfold price
  rw [this]
  ring

/-- Make a calendar if the first day is affordable and there's room. -/
private theorem make {D t n slots j : ℕ} {cap : ℝ} {a : ℤ} (hr : 1 ≤ r) (hH : 0 ≤ H)
    (hp : price H r n j ≤ cap)
    (h : ∀ d ≤ slots, let k := (j : ℤ) + a * (d : ℤ);
      ((2 * (D * Nat.log 2 t) : ℕ) : ℤ) ≤ k ∧ k ≤ (t : ℤ)^2) :
    ∃ c : Calendar, c.Valid D t n slots a r H cap ∧ c.slot 0 = j := by
  have pos : 0 < r := by positivity
  let day (d : ℕ) := (j + a * (min d slots : ℕ)).toNat
  have exact_day (d : ℕ) : (day d : ℤ) = j + a * (min d slots : ℕ) :=
    Int.toNat_of_nonneg ((h _ (min_le_right d slots)).1.trans' (by positivity))
  have zero : day 0 = j := by simpa using exact_day 0
  have shift {d : ℕ} (hd : d ≤ slots) : (day d : ℤ) - j = a * d := by
    rw [exact_day, min_eq_left hd]
    omega
  refine ⟨⟨day,price H r n,fun _ ↦ by unfold price; positivity⟩, ?_, zero⟩
  constructor
  · intro d
    have hh := h _ (min_le_right d slots)
    rw [← exact_day] at hh
    dsimp only at hh
    exact_mod_cast hh
  · intro d hd
    simpa only [zero] using shift hd
  · intro j
    change _ ≤ _ / _ * _
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  · refine le_trans ?_ hp
    change H * r^(D * Nat.log 2 t) / _ ≤ H * r^j / _
    have le : D * Nat.log 2 t ≤ j := by
      have hl := (h 0 slots.zero_le).1
      simp only [Nat.cast_zero,mul_zero,add_zero] at hl
      omega
    gcongr
  · intro d hd
    change price H r n (day d) ≤ _
    rw [price_shift pos n (shift hd)]
    gcongr

private theorem small_price (hr : 1 ≤ r) (hH : 0 ≤ H) (D b : ℕ) :
    ∀ᶠ n in atTop, price H r n (D * Nat.log 2 n + b) ≤ slim n := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r ^ D ≤ (2 : ℝ)^k :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (r ^ D))).exists
  have t : Tendsto (fun n : ℕ ↦ (2 * H * r^b) * ((Real.sqrt n)^(2 * (k+1)) *
      Real.exp (-Real.sqrt n))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * (k+1))).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 * H * r^b)
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn hn'
  change _ * (_ * _) ≤ 1 at hn
  rw [pow_mul, Real.sq_sqrt (by positivity), pow_succ] at hn
  rw [slim, ← one_div, le_div_iff₀ (by positivity)]
  have pos : 0 < r := by positivity
  have lp : r^(D * Nat.log 2 n) ≤ (n : ℝ)^k := by
    rw [pow_mul]
    apply le_trans (pow_le_pow_left₀ (by positivity) hk _)
    rw [← pow_mul, mul_comm k, pow_mul]
    gcongr
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  unfold price
  rw [pow_add,div_eq_mul_inv,← Real.exp_neg]
  calc
    _ ≤ H * ((n : ℝ)^k * r^b) * Real.exp (-Real.sqrt n) * (2 * n) := by
      have : (n:ℝ) + 1 ≤ 2 * n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
      gcongr
    _ = _ := by ring
    _ ≤ _ := hn

private theorem room (C b : ℕ) : ∀ᶠ t in atTop, C*t + b ≤ t^2 := by
  filter_upwards [eventually_ge_atTop (C+1), eventually_ge_atTop b] with n hn hb
  nlinarith

/-- Little calendar, and for positive degree also linked big calendar. -/
theorem calendars (hr : 1 ≤ r) (hH : 0 ≤ H) (a : ℤ) (D slots : ℕ) :
    ∀ᶠ n in atTop, ∃ c : Calendar, c.Valid D n n slots a r H (slim n) ∧
      (0 < a → ∃ c' : Calendar,
        c'.Valid D (2^n) n (slots + 2^n) a r H ((r^a)^(2*D*n)) ∧
        (c'.slot 0 : ℤ) - c.slot 0 = a * ((2*D*n : ℕ) : ℤ)) := by
  let b := a.natAbs * slots
  filter_upwards [small_price hr hH (2*D) b, room (2*D) (b+b),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).eventually
      (room (2*D + a.natAbs*(2*D) + a.natAbs) (b+b))] with n hp hrm hrm'
  let j := 2*D * Nat.log 2 n + b
  have start (d : ℕ) (hd : d ≤ slots) :
      ↑(2 * (D * Nat.log 2 n) : ℕ) ≤ (j : ℤ) + a * d ∧
        (j : ℤ) + a * d ≤ (n : ℤ)^2 := by
    have : |a * (d : ℤ)| ≤ b := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      simp only [b, Nat.cast_mul, Int.natCast_natAbs]
      gcongr
    obtain ⟨hl,hu⟩ := abs_le.mp this
    constructor
    · rw [← mul_assoc]
      simp only [j,Nat.cast_add]
      omega
    · apply le_trans (add_le_add_right hu _)
      norm_cast
      apply le_trans _ hrm
      rw [← add_assoc]
      dsimp [j]
      gcongr
      exact Nat.log_le_self _ _
  obtain ⟨c,hc,hcj⟩ := make hr hH hp start
  refine ⟨c,hc,fun ha ↦ ?_⟩
  let k := j + a.natAbs * (2*D*n)
  have ac : ↑a.natAbs = a := by rw [Int.natCast_natAbs, abs_of_pos ha]
  have gap : (k : ℤ) - j = a * ((2*D*n : ℕ) : ℤ) := by
    unfold k
    rw [Nat.cast_add,Nat.cast_mul,ac]
    omega
  have hp' : price H r n k ≤ (r^a)^(2*D*n) := by
    rw [price_shift (by positivity) n gap]
    exact mul_le_of_le_one_left (by positivity) (hp.trans (slim_le _))
  have both (d : ℕ) (hd : d ≤ slots + 2^n) :
      ↑(2 * (D * Nat.log 2 (2^n)) : ℕ) ≤ (k : ℤ) + a * d ∧
        (k : ℤ) + a * d ≤ ((2^n : ℕ) : ℤ)^2 := by
    rw [Nat.log_pow (by decide), ← ac, ← mul_assoc]
    norm_cast
    constructor
    · have ge : 2*D*n ≤ a.natAbs * (2*D*n) := Nat.le_mul_of_pos_left _ (by omega)
      unfold k
      omega
    · have hn : n ≤ 2^n := (Nat.lt_two_pow_self).le
      have hn' := (Nat.log_le_self 2 n).trans hn
      calc
        _ ≤ 2*D * 2^n + b + a.natAbs * (2*D*2^n) + a.natAbs * (slots + 2^n) := by
          unfold k j
          gcongr
        _ = _ := by dsimp [b]; ring
        _ ≤ _ := hrm'
  obtain ⟨c',hc',hck⟩ := make hr hH hp' both
  exact ⟨c',hc',by rw [hcj,hck]; exact gap⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast
