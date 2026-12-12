module

public import OAI.NumberTheory.Transcendence.Compiler.Slots.Spec
import OAI.NumberTheory.Transcendence.Compiler.Slots.Packing
import OAI.NumberTheory.Transcendence.Compiler.Samples
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Slots to compiler: numerical estimates and aggregate rules

We have `s` slots with base and state dimensions `b` and `h`. Tensoring
slots multiplies dimensions in the gate (but adds dimensions of
polynomial variable sets); the slack goes from `a` to `a^s`.
For the underlying compiler we choose a grid a bit smaller than
the sampling side: its total degree stays below the sampling side.
Even in the budget the reduced grid size is enough.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Slots.Scale

open Real (exp log)

variable {p : Scale} {b h s : ℕ}

/-- The grid size of the compiler instance. -/
def grid (p : Scale) : ℕ := ⌊(p.k : ℝ) / p.a ^ 3⌋₊

/-- The log allowance of the compiler instance. -/
def limit (p : Scale) : ℝ := p.A * p.m

/-- Precision threshold of the compiler instance. -/
def threshold (p : Scale) : ℝ :=
  ((p.a^5)^10)^101 * (p.limit + p.limit)

/-- Adjust the per-slot width bound to an aggregate width bound.
The conditional is only for better definitional behavior at one slot. -/
def bulk (p : Scale) (s : ℕ) : Scale :=
  { p with a := if s = 1 then p.a else p.a ^ s }

theorem bulk_a (p : Scale) (s : ℕ) : (p.bulk s).a = p.a ^ s := by
  simp only [bulk]
  split
  · subst s; simp
  · rfl

namespace Valid

variable (v : p.Valid b h s)
include v

/-! ## Absorption -/

theorem a_one : 1 ≤ p.a := (by norm_num : (1 : ℝ) ≤ 100).trans v.plenty
theorem a_pos : 0 < p.a := zero_lt_one.trans_le v.a_one

private theorem up {i j : ℕ} (le : i ≤ j) : p.a ^ i ≤ p.a ^ j :=
  pow_le_pow_right₀ v.a_one le

private theorem rise {j : ℕ} (hj : 1 ≤ j) : p.a ≤ p.a ^ j :=
  (pow_one p.a).ge.trans (v.up hj)

private theorem room (i : ℕ) : 100 * p.a ^ i ≤ p.a ^ (i+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right v.plenty (pow_nonneg v.a_pos.le _)

theorem log_k : p.a ^ 1000 ≤ log p.k := by
  rw [← Real.log_exp (p.a ^ 1000)]
  exact Real.log_le_log (Real.exp_pos _) v.size

private theorem modest_cube : 10000 ≤ p.a ^ 3 :=
  (by
    calc
      (10000 : ℝ) ≤ 100 ^ 3 := by norm_num
      _ ≤ p.a ^ 3 := pow_le_pow_left₀ (by norm_num) v.plenty _)

private theorem square_cube : 100 * p.a ^ 2 ≤ p.a ^ 3 := v.room 2

theorem power_loss {n : ℕ} (hn : (n : ℝ) ≤ p.a ^ 3) :
    p.a ^ n ≤ exp (p.a ^ 5) := by
  calc
    _ ≤ exp p.a ^ n := pow_le_pow_left₀ v.a_pos.le
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      calc
        _ ≤ p.a ^ 3 * p.a := mul_le_mul_of_nonneg_right hn v.a_pos.le
        _ ≤ p.a ^ 5 := (pow_succ p.a 3).ge.trans (v.up (by decide))

private theorem loss_le : exp (p.a ^ 5) ≤ exp (p.a ^ 1000) :=
  Real.exp_le_exp.mpr (v.up (by decide))

theorem power_k {n : ℕ} (hn : (n : ℝ) ≤ p.a ^ 3) : p.a ^ n ≤ p.k :=
  (v.power_loss hn).trans (v.loss_le.trans v.size)

theorem power_A {n : ℕ} (hn : (n : ℝ) ≤ p.a ^ 3) : p.a ^ n ≤ p.A :=
  (v.power_loss hn).trans (v.loss_le.trans v.allowance)

theorem a_k : p.a ≤ p.k :=
  (pow_one p.a).ge.trans (v.power_k (le_trans (by norm_num) v.modest_cube))

theorem k_one : (1 : ℝ) ≤ p.k := v.a_one.trans v.a_k
theorem k_pos : (0 : ℝ) < p.k := zero_lt_one.trans_le v.k_one

theorem a_A : p.a ≤ p.A :=
  (pow_one p.a).ge.trans (v.power_A (le_trans (by norm_num) v.modest_cube))

theorem A_one : 1 ≤ p.A := v.a_one.trans v.a_A
theorem A_pos : 0 < p.A := zero_lt_one.trans_le v.A_one

theorem power_m {n : ℕ} (hn : n ≤ (b+h)*s+4) : (p.k : ℝ)^n ≤ p.m :=
  (pow_le_pow_right₀ v.k_one hn).trans v.length

theorem m_one : 1 ≤ p.m := (one_le_pow₀ v.k_one).trans v.length
theorem m_pos : 0 < p.m := zero_lt_one.trans_le v.m_one

theorem m_limit : p.m ≤ p.limit := le_mul_of_one_le_left v.m_pos.le v.A_one

theorem limit_pos : 0 < p.limit := v.m_pos.trans_le v.m_limit

private theorem ample : 10 * (p.m + p.a * p.m) ≤ p.limit := by
  rw [show 10 * (p.m + p.a * p.m) = (10 + 10*p.a)*p.m by ring]
  have : 10 + 10*p.a ≤ p.a^2 := by
    have : 100 * p.a ≤ p.a ^ 2 := by simpa using v.room 1
    linarith only [this, v.plenty]
  exact mul_le_mul_of_nonneg_right
    (this.trans (v.power_A (le_trans (by norm_num) v.modest_cube))) v.m_pos.le

/-! ## Slot count and dimensions -/

theorem slots_cube : (s : ℝ) ≤ p.a ^ 3 := v.slots.trans (v.rise (by decide))

theorem padding : p.a ≤ p.a ^ s := v.rise v.slot_pos

theorem slot_overhead : s * p.a ≤ p.a ^ s := by
  rcases eq_or_lt_of_le (show 1 ≤ s from v.slot_pos) with e|e
  · rw [← e]; simp
  · exact (mul_le_mul_of_nonneg_right v.slots v.a_pos.le).trans
      ((sq p.a).ge.trans (v.up e))

theorem bs : ((b*s : ℕ) : ℝ) ≤ p.a ^ 2 := by
  rw [Nat.cast_mul, sq]
  exact mul_le_mul v.base v.slots (Nat.cast_nonneg _) v.a_pos.le

theorem hs : ((h*s : ℕ) : ℝ) ≤ p.a ^ 2 := by
  rw [Nat.cast_mul, sq]
  exact mul_le_mul v.state v.slots (Nat.cast_nonneg _) v.a_pos.le

theorem slack : 100 + ((b*s : ℕ) : ℝ) + ((h*s : ℕ) : ℝ) ≤ p.a^5 := by
  refine le_trans ?_ (v.up (by decide : 3 ≤ 5))
  linarith only [v.bs, v.hs, v.modest_cube, v.square_cube]

omit v in
private theorem bs_bound : b*s ≤ (b+h)*s :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

omit v in
private theorem hs_bound : h*s ≤ (b+h)*s :=
  Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-! ## Grid reduction -/

private theorem grid_top : p.a ^ 3 * p.grid ≤ p.k := by
  rw [mul_comm, ← le_div_iff₀ (pow_pos v.a_pos 3)]
  exact Nat.floor_le (div_nonneg v.k_pos.le (pow_pos v.a_pos _).le)

theorem grid_le : (p.grid : ℝ) ≤ p.k :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ v.a_one)).trans v.grid_top

private theorem grid_one : (1 : ℝ) ≤ p.grid := by
  have : (1 : ℝ) ≤ p.k / p.a^3 := (one_le_div (pow_pos v.a_pos _)).mpr
    (v.power_k (le_trans (by norm_num) v.modest_cube))
  unfold Scale.grid
  exact_mod_cast Nat.le_floor (show ((1 : ℕ):ℝ) ≤ _ from (Nat.cast_one).le.trans this)

theorem grid_pos : (0 : ℝ) < p.grid := zero_lt_one.trans_le v.grid_one

private theorem grid_low : (p.k : ℝ) ≤ p.a ^ 4 * p.grid := by
  have hdiv : p.k / p.a ^ 3 < p.grid + (1 : ℝ) := Nat.lt_floor_add_one _
  have hsum : p.grid + (1 : ℝ) ≤ p.a * p.grid := by
    calc
      _ ≤ (2 : ℝ) * p.grid := by linarith only [v.grid_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (by norm_num) v.plenty) v.grid_pos.le
  have := (div_le_iff₀ (pow_pos v.a_pos _)).mp (hdiv.le.trans hsum)
  exact this.trans (by apply le_of_eq; ring)

/-- Uniform grid-loss estimate including the bulk width factor. -/
theorem loss {d : ℕ} (hd : (d : ℝ) ≤ 4 * p.a^2) :
    p.a ^ s * (p.k : ℝ)^d ≤ exp (p.a^5) * (p.grid : ℝ)^d := by
  calc
    _ ≤ p.a ^ s * (p.a ^ 4 * p.grid)^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ v.k_pos.le v.grid_low _) (pow_pos v.a_pos _).le
    _ = p.a ^ (s + 4*d) * (p.grid : ℝ)^d := by rw [mul_pow, pow_add, pow_mul, mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (v.power_loss ?_) (by positivity)
      push_cast
      have : p.a ≤ p.a^2 := v.rise (by decide)
      linarith only [v.square_cube, hd, v.slots, this]

private theorem log_low : log p.k ≤ log p.grid + p.a^5 := by
  have : (p.k : ℝ) ≤ exp (p.a^5) * p.grid :=
    v.grid_low.trans (mul_le_mul_of_nonneg_right
      (v.power_loss (le_trans (by norm_num) v.modest_cube)) v.grid_pos.le)
  have := Real.log_le_log v.k_pos this
  rwa [Real.log_mul (Real.exp_pos _).ne' v.grid_pos.ne', Real.log_exp, add_comm] at this

private theorem log_half : log p.k / 2 ≤ log p.grid := by
  have : 100 * p.a^5 ≤ log p.k :=
    (v.room 5).trans ((v.up (by decide)).trans v.log_k)
  linarith only [this, v.log_low, pow_pos v.a_pos 5]

theorem log_grid : (p.a ^ 5) ^ 100 ≤ log p.grid := by
  rw [← pow_mul]
  refine le_trans ?_ v.log_half
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 100)
    (pow_pos v.a_pos _).le).trans ((v.room _).trans ((v.up (by decide)).trans v.log_k))

theorem degree : 4 * (b*s + h*s) * p.grid ≤ p.k - 1 := by
  apply Nat.le_sub_one_of_lt
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ v.grid_pos) v.grid_top
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linarith only [v.bs, v.hs, v.modest_cube, v.square_cube]

theorem grid_length :
    10 * ((p.grid : ℝ)^(b*s+1) + log p.N) ≤ p.limit := by
  refine le_trans ?_ v.ample
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact (pow_le_pow_left₀ v.grid_pos.le v.grid_le _).trans
      (v.power_m (Nat.add_le_add bs_bound (by decide)))
  · exact (Real.log_le_log (by exact_mod_cast v.idle_pos) v.idle).trans (Real.log_exp _).le

/-! ## Compiler costs and precision -/

theorem game_cost : ((p.a^5)^10)^100 ≤ p.A := by
  rw [← pow_mul, ← pow_mul]
  exact v.power_A (le_trans (by norm_num) v.modest_cube)

theorem prec_ge {t P : ℝ} (ht : 0 ≤ t) : P + s * (t+2) ≤ p.prec t P := by
  have sa : (s : ℝ) ≤ p.A := v.slots.trans v.a_A
  have m2 : 2 ≤ p.m := by
    have : (p.k : ℝ) ≤ p.m := (pow_one _).ge.trans (v.power_m (by omega))
    exact (le_trans (by norm_num) v.plenty).trans (v.a_k.trans this)
  rw [prec, add_comm p.m]
  have := v.A_pos
  gcongr

theorem threshold_pos : 0 < p.threshold :=
  mul_pos (pow_pos (pow_pos (pow_pos v.a_pos _) _) _) (add_pos v.limit_pos v.limit_pos)

private theorem target_room : 2 * p.a^5050 + 1 + p.a ≤ p.A := by
  have rise : p.a ≤ p.a^5050 := v.rise (by decide)
  have room : 100 * p.a^5050 ≤ p.A :=
    (v.room _).trans (v.power_A (le_trans (by norm_num) v.modest_cube))
  linarith only [rise, room, v.plenty]

theorem prec_target : p.prec (p.a * p.m) p.threshold ≤ p.target := by
  rw [prec, Scale.threshold, ← pow_mul, ← pow_mul, target]
  calc
    _ = (2 * p.a^5050 + 1 + p.a) * p.limit := by unfold limit; ring
    _ ≤ p.A * p.limit := mul_le_mul_of_nonneg_right v.target_room v.limit_pos.le
    _ = _ := by rw [limit, sq, mul_assoc]

theorem threshold_le : p.threshold ≤ p.target :=
  (le_add_of_nonneg_right (mul_nonneg v.A_pos.le
    (add_nonneg v.m_pos.le (mul_nonneg v.a_pos.le v.m_pos.le)))).trans v.prec_target

/-! ## Good -/

theorem sample_ratio : p.m / p.k ≤ p.limit / p.grid :=
  div_le_div₀ v.limit_pos.le v.m_limit v.grid_pos v.grid_le

theorem interp_cost {d : ℕ} (le : d ≤ p.k - 1) :
    p.m + ((b*s : ℕ) : ℝ) * ((d+1 : ℝ) * (2*(d+1 : ℝ)+3)) ≤ p.limit := by
  have kb : 100 ≤ (p.k : ℝ) := v.plenty.trans v.a_k
  have kpos : 0 < p.k := by exact_mod_cast v.k_pos
  have kd : (d : ℝ) + 1 ≤ p.k := by exact_mod_cast (show d+1 ≤ p.k by omega)
  have bb := v.bs.trans (v.power_k (le_trans (by norm_num) v.modest_cube))
  calc
    _ ≤ p.m + p.k * (p.k * (p.k : ℝ)^2) := by
      have sq : 2 * (d+1 : ℝ) + 3 ≤ (p.k : ℝ)^2 := by nlinarith only [kd, kb]
      gcongr
    _ ≤ p.m + p.m := by
      rw [← pow_succ', ← pow_succ']
      gcongr
      exact v.power_m (by omega)
    _ ≤ p.limit := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) v.plenty).trans v.a_A) v.m_pos.le

theorem width_cost {d : ℕ} (le : (d : ℝ) ≤ (p.bulk s).a * p.k) :
    (p.grid : ℝ) * d ≤ p.limit := by
  rw [bulk_a] at le
  calc
    _ ≤ p.k * (p.a^s * p.k) := mul_le_mul v.grid_le le (by positivity) v.k_pos.le
    _ ≤ p.k * ((p.k : ℝ)*p.k) := by
      have := v.power_k v.slots_cube
      gcongr
    _ ≤ p.limit := by
      rw [← sq, ← pow_succ']
      exact (v.power_m (by omega)).trans v.m_limit

private theorem bulk_format {n : ℕ} (le : n ≤ (b+h)*s) :
    (p.bulk s).a * (p.k : ℝ)^n ≤ exp p.m := by
  rw [bulk_a]
  calc
    _ ≤ (p.k : ℝ)^(n+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (v.power_k v.slots_cube) (by positivity)
    _ ≤ _ := (v.power_m (by omega)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem mem_format : (p.bulk s).a * (p.k : ℝ)^(b*s + h*s) ≤ exp p.limit :=
  (v.bulk_format (by rw [add_mul])).trans (Real.exp_le_exp.mpr v.m_limit)

theorem state_format : (p.bulk s).a * (p.k : ℝ)^(h*s) ≤ exp p.limit :=
  (v.bulk_format hs_bound).trans (Real.exp_le_exp.mpr v.m_limit)

theorem sector_format : p.cap b s ≤ exp p.limit := by
  have pa : p.a ≤ (p.bulk s).a := (bulk_a ..).symm ▸ v.padding
  rw [cap, mul_right_comm]
  calc
    _ ≤ exp p.m * exp (p.a*p.m) := mul_le_mul
      ((mul_le_mul_of_nonneg_right pa (by positivity)).trans (v.bulk_format bs_bound))
      v.idle (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [v.ample, v.limit_pos]

/-! ## Terminal -/

theorem slope_grid :
    (p.bulk s).a * (p.k : ℝ)^(h*s) ≤ exp (p.a^5) * (p.grid : ℝ)^(h*s) := by
  rw [bulk_a]
  exact v.loss (v.hs.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))

theorem kernel_grid :
    (p.bulk s).a * p.k ≤ exp (p.a^5) * p.grid := by
  rw [bulk_a]
  have : ((1 : ℕ) : ℝ) ≤ 4 * p.a^2 := by
    norm_num
    linarith only [v.rise (by decide : 1 ≤ 2), v.a_one]
  simpa only [pow_one] using v.loss this

theorem sector_grid :
    p.cap b s ≤ exp (p.a^5) * p.N * (p.grid : ℝ)^(b*s) := by
  rw [cap, mul_right_comm p.a, mul_right_comm (exp _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right v.padding (by positivity)).trans
      (v.loss (v.bs.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))))
    (by positivity)

/-- Reduction from the slot system's thinness criterion. -/
theorem plane_cost (d : ℕ) :
    (p.k : ℝ)^(((b*s : ℕ):ℝ) - d - p.a⁻¹) * (p.grid : ℝ)^d ≤
      exp ((((b*s : ℕ) : ℝ) - (p.a^5)⁻¹) * log p.grid) := by
  rw [Real.rpow_def_of_pos v.k_pos]
  have eg : (p.grid : ℝ)^d = exp (d * log p.grid) := by
    rw [Real.exp_nat_mul, Real.exp_log v.grid_pos]
  rw [eg, ← Real.exp_add, Real.exp_le_exp]
  have up : log p.grid ≤ log p.k := Real.log_le_log v.grid_pos v.grid_le
  have pos : 0 ≤ log p.k := Real.log_nonneg v.k_one
  have half₁ : (((b*s : ℕ):ℝ)) * p.a^5 ≤ (log p.k / 2) / p.a := by
    rw [le_div_iff₀ v.a_pos, le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * (p.a^2 * p.a^5 * p.a) := by
        have := v.a_pos
        have := v.bs
        gcongr
      _ = 2 * p.a^8 := by ring
      _ ≤ 100 * p.a^8 := mul_le_mul_of_nonneg_right (by norm_num) (pow_pos v.a_pos _).le
      _ ≤ _ := (v.room 8).trans ((v.up (by decide)).trans v.log_k)
  have half₂ : log p.grid / p.a^5 ≤ (log p.k / 2) / p.a := by
    rw [div_div]
    apply div_le_div₀ pos up (mul_pos (by norm_num) v.a_pos)
    exact ((mul_le_mul_of_nonneg_right ((le_trans (by norm_num) v.plenty)) v.a_pos.le).trans
      (sq p.a).ge).trans (v.up (by decide))
  simp only [div_eq_mul_inv] at half₁ half₂
  linarith only [half₁, half₂,
    mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left v.log_low (Nat.cast_nonneg (α := ℝ) (b*s))]

theorem alphabet_cost {n : ℕ} {q : ℝ}
    (le : (n : ℝ) ≤ exp (s*q)) (hq : 0 ≤ q) (hq' : q^8 ≤ log p.k) :
    log n ^ 4 ≤ log p.grid := by
  have ln : log n ≤ s*q := by
    cases n with
    | zero => simpa only [Nat.cast_zero, Real.log_zero] using
        mul_nonneg (Nat.cast_nonneg s) hq
    | succ n => exact (Real.log_le_log (by positivity) le).trans (Real.log_exp _).le
  refine (pow_le_pow_left₀ (Real.log_natCast_nonneg n) ln _).trans
    (le_trans ?_ v.log_half)
  rw [le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  apply (sq_le_sq₀ (by positivity) (Real.log_natCast_nonneg _)).mp
  calc
    _ = 4 * (s:ℝ)^8 * q^8 := by ring
    _ ≤ (100 * p.a^8) * log p.k := by
      have := v.slots
      have := v.a_pos
      gcongr
      norm_num
    _ ≤ log p.k ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        ((v.room 8).trans ((v.up (by decide)).trans v.log_k)) (Real.log_natCast_nonneg _)

private theorem slack_fee : exp (p.a^5) / p.A ≤ exp (-((p.a^5)^12)) := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ v.A_pos (Real.exp_pos _), one_mul,
    ← Real.exp_add, ← pow_mul]
  refine le_trans (Real.exp_le_exp.mpr ?_) v.allowance
  calc
    _ ≤ p.a^60 + p.a^60 := add_le_add (v.up (by decide)) le_rfl
    _ ≤ 100 * p.a^60 := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_pos v.a_pos _).le
    _ ≤ _ := (v.room 60).trans (v.up (by decide))

theorem budget :
    5 * p.fee b h s ≤ exp (-((p.a^5)^12)) * p.N * (p.grid : ℝ) ^ (2*(b*s+h*s)) := by
  let d := 2*(b*s+h*s)
  have hd : (d : ℝ) ≤ 4*p.a^2 := by
    unfold d
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith only [v.bs, v.hs]
  rw [fee, show 2*(b+h)*s=d by dsimp [d]; ring]
  have le5 : 5 ≤ p.a ^ s := ((le_trans (by norm_num) v.plenty).trans v.padding)
  calc
    _ = 5 * (p.k : ℝ)^d / p.A * p.N := by ring
    _ ≤ exp (p.a^5) * (p.grid : ℝ)^d / p.A * p.N := by
      have h₁ := (mul_le_mul_of_nonneg_right le5 (by positivity)).trans (v.loss hd)
      have := v.A_pos
      gcongr
    _ = exp (p.a^5) / p.A * p.N * (p.grid : ℝ)^d := by ring
    _ ≤ _ := by gcongr; exact v.slack_fee

/-! ## Rank costs -/

private theorem rank_total {c z : ℝ} (hc : 0 ≤ c) (hca : c * p.a ≤ p.A)
    (hz : z ≤ p.cap b s) :
    c * z * (p.k : ℝ)^((b+2*h)*s) / p.A^2 ≤ p.fee b h s := by
  calc
    _ ≤ c * p.cap b s * (p.k : ℝ)^((b+2*h)*s) / p.A^2 := by gcongr
    _ = (c*p.a) * (p.N * (p.k : ℝ)^(2*(b+h)*s)) / p.A^2 := by
      rw [cap, show 2*(b+h)*s = b*s + (b+2*h)*s by ring, pow_add]
      ac_rfl
    _ ≤ p.A * (p.N * (p.k : ℝ)^(2*(b+h)*s)) / p.A^2 := by gcongr
    _ = p.fee b h s := by
      rw [fee, sq, mul_div_mul_left _ _ v.A_pos.ne']

omit v in
theorem rank_single (v : p.Valid b h 1) {z : ℝ} (hz : z ≤ p.cap b 1) :
    p.rank b h z ≤ p.fee b h 1 := by
  simpa only [rank, mass, one_mul, mul_one] using
    v.rank_total zero_le_one ((one_mul p.a).le.trans v.a_A) hz

private theorem rank_coeff : (s * (p.a^2)^s) * p.a ≤ p.A := by
  calc
    _ ≤ (p.a * (p.a^2)^s) * p.a := by
      have := v.a_pos
      have := v.slots
      gcongr
    _ = p.a^(2*s+1+1) := by rw [pow_succ _ (2*s+1), pow_succ' _ (2*s), pow_mul]
    _ ≤ _ := by
      apply v.power_A
      push_cast
      linarith only [v.rise (by decide : 1 ≤ 2), v.plenty, v.square_cube, v.slots]

open Fintype (card)

omit v in
theorem rank_tensor {S : Type} [Fintype S] [DecidableEq S] (v : p.Valid b h (card S))
    {x ρ : ℝ} {z D : S → ℝ}
    (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (hz : ∀ i, 0 ≤ z i) (hD : ∀ i, 0 ≤ D i)
    (sectors : x * (∏ i, z i) ≤ p.cap b (card S))
    (width : ∀ i, D i ≤ p.a^2 * p.mass b h (z i)) :
    x * (∑ i, ρ * p.rank b h (z i) * ∏ j ∈ Finset.univ.erase i, D j)
      ≤ ρ * p.fee b h (card S) := by
  let W (i : S) := p.a^2 * p.mass b h (z i)
  have term (i : S) :
      ρ * p.rank b h (z i) * (∏ j ∈ Finset.univ.erase i, D j)
        ≤ (ρ / p.A^2) * ∏ j, W j := by
    have pos : 0 ≤ p.mass b h (z i) := mul_nonneg (hz i) (by positivity)
    have mass_le : p.mass b h (z i) ≤ W i :=
      le_mul_of_one_le_left pos (one_le_pow₀ v.a_one)
    rw [rank, mul_div_left_comm ρ, mul_comm (p.mass ..), mul_assoc,
      ← Finset.mul_prod_erase _ W (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul mass_le ?_ ?_ (pos.trans mass_le))
      (by positivity)
    · exact Finset.prod_le_prod₀ (fun j _ => hD j) (fun j _ => width j)
    · exact Finset.prod_nonneg (fun j _ => hD j)
  calc
    _ ≤ x * (∑ _i : S, (ρ / p.A^2) * ∏ j, W j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => term i)) hx
    _ = ρ * ((card S * (p.a^2)^card S) * (x * ∏ i, z i) *
          (p.k : ℝ)^((b+2*h)*card S) / p.A^2) := by
      rw [pow_mul]
      simp only [W, mass, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (v.rank_total (by positivity) v.rank_coeff sectors) hρ

end Valid

/-! ## Aggregate rules -/

open Fintype (card)
open Tensor.Sensor
open MumfordTate.L (layout)

/-- Application of the compiler after aggregating all slots into one gate.
`b`, `h` are still single-slot dimensions; `B`, `H` are aggregate
variable sets of dimensions `b*s` and `h*s`. -/
structure Aggregate (p : Scale) (b h s : ℕ) (B H : Type)
    [Fintype B] [Fintype H] (g : p.Arena) : Prop where
  good {Z Y M Y' M' A C : Type} [Fintype Z]
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
    {T : Matrix (C × M') (A × M) ℂ}
    {U : Matrix (Z × Y' × M') (Z × Y × M) ℂ}
    {pick : Z → (B → ℂ) → Prop}
    (e : (p.bulk s).Chart B H Y M Y' M')
    (fits : (p.bulk s).Fits (card B) (card H) Y M Y' M')
    (sectors : (card Z : ℝ) ≤ p.cap b s)
    (close : CloseFrom (p.fee b h s) (-p.threshold) (layout U) T)
    (reads : ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w)
    (rich : p.Rich pick) :
    ¬ g.lost 0 (p.fee b h s) T
  terminal {Z Y M Y' M' A C : Type} [Fintype Z]
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
    {T : Matrix (C × M') (A × M) ℂ}
    {U : Matrix (Z × Y' × M') (Z × Y × M) ℂ}
    {P : ℝ} {w : Z → B → ℂ} {K : Kernel B (Y' × M') (Y × M)}
    (fits : (p.bulk s).Fits (card B) (card H) Y M Y' M')
    (sectors : (card Z : ℝ) ≤ p.cap b s)
    (degree : ∃ d : ℕ, (d : ℝ) ≤ (p.bulk s).a * p.k ∧ K.LowDeg d)
    (alphabet : ∃ q : ℝ, (K.size : ℝ) ≤ exp (s*q) ∧ 0 ≤ q ∧ q^8 ≤ log p.k)
    (close : CloseFrom (p.fee b h s) (-P) T (layout U))
    (expands : Expands w K U)
    (thin : Samples.Thin p.a p.k w) :
    Falters g 1 (4 * p.fee b h s) P T

private def setup (p : Scale) (B H : Type) [Fintype B] [Fintype H] : Setup where
  B := B
  H := H
  I := Fin p.N
  k := p.grid
  Λ := p.a^5
  L := p.limit

variable {B H : Type} [Fintype B] [Fintype H]

section
variable (v : p.Valid b h s) (hb : card B = b*s) (hh : card H = h*s)
include v hb hh

private theorem Valid.setup_valid : (setup p B H).Valid := by
  constructor
  · change 0 < card B
    rw [hb]
    exact Nat.mul_pos v.base_pos v.slot_pos
  · exact ⟨(⟨0, v.idle_pos⟩ : Fin p.N)⟩
  · simpa only [← hb, ← hh] using! v.slack
  · exact v.log_grid
  · change 10 * ((p.grid : ℝ)^(card B + 1) + log (card (Fin p.N))) ≤ p.limit
    rw [Fintype.card_fin, hb]
    exact v.grid_length

private theorem Valid.demo
    {Z Y M Y' M' : Type} [Fintype Z]
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {U : Matrix (Z × Y' × M') (Z × Y × M) ℂ}
    {pick : Z → (B → ℂ) → Prop}
    (e : (p.bulk s).Chart B H Y M Y' M')
    (fits : (p.bulk s).Fits (card B) (card H) Y M Y' M')
    (sectors : (card Z : ℝ) ≤ p.cap b s)
    (reads : ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w)
    (rich : p.Rich pick) :
    Nonempty ((setup p B H).Demonstration U p.limit) := by
  obtain ⟨I,J,iI,iJ,f,w,hI,hf,act,solves,size⟩ := rich
  rw [hb, hh] at fits
  have deg : (setup p B H).degree ≤ p.k - 1 := by
    simpa only [← hb, ← hh] using! v.degree
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    ((Fintype.card_fin p.N).le.trans hI)
  obtain ⟨d,le,y,m⟩ := e.degree
  refine ⟨{
    y' := e.y'
    m' := e.x'
    y := e.y
    m := e.x
    states := e.state.mono deg
    memory := e.memory.mono deg
    J := J
    pick := f ∘ (i.prodMap (.refl J))
    inj := hf.comp (i.prodMap (.refl J)).injective
    sample := fun j => w (i j)
    solves := ?_
    action := fun j k => reads _ _ (act (i j) k)
    size := fun j k l => (size (i j) k l).trans (Real.exp_le_exp.mpr v.sample_ratio)
    sufficient := v.limit_pos.le
    widths := ⟨d, v.width_cost le, y, m⟩
    sectors := sectors.trans v.sector_format
    stateIn := fits.state.trans v.state_format
    stateOut := fits.state'.trans v.state_format
    memIn := fits.mem.trans v.mem_format
    memOut := fits.mem'.trans v.mem_format
  }⟩
  intro j
  refine ((solves (i j)).lower deg).mono ?_
  rw [hb]
  exact v.interp_cost deg

theorem Valid.aggregate [Principle] : ∃ g, Aggregate p b h s B H g := by
  obtain ⟨G⟩ := Principle.strategy _ (v.setup_valid hb hh)
  have c0 : 0 ≤ (setup p B H).cost :=
    pow_nonneg (pow_nonneg (pow_nonneg v.a_pos.le _) _) _
  let g : p.Arena := G.toGame.increase v.limit_pos.le le_rfl c0 v.game_cost
  refine ⟨g, ?_, ?_⟩
  · intro Z Y M Y' M' A C _ _ _ _ _ _ _ T U pick e fits sectors close reads rich lost
    obtain ⟨D⟩ := v.demo hb hh e fits sectors reads rich
    obtain ⟨L,R,ne⟩ := close
    exact G.good D ne.symm (lost.warp L R)
  · intro Z Y M Y' M' A C _ _ _ _ _ _ _ T U P w K fits sectors degree alpha close expands thin
    refine close.falters (show _ ≤ 5 * p.fee b h s from (by linarith)) ?_
    rw [hb, hh] at fits
    obtain ⟨n,le,deg⟩ := degree
    obtain ⟨q,size,hq,small⟩ := alpha
    obtain ⟨d,hd,cover⟩ := thin
    let t := setup p B H
    have tb : t.b = b*s := hb
    have th : t.h = h*s := hh
    have ti : card t.I = p.N := Fintype.card_fin p.N
    refine Strategy.terminal_of_expands (s := t) G expands ?_ ?_ ?_
      deg (le.trans v.kernel_grid) (v.alphabet_cost size hq small) cover hd ?_ le_rfl ?_
    · rw [tb, ti]; exact sectors.trans v.sector_grid
    · rw [th]; exact fits.state.trans v.slope_grid
    · rw [th]; exact fits.state'.trans v.slope_grid
    · rw [tb, hb]; exact v.plane_cost d
    · rw [Setup.budget, ti, tb, th]
      exact v.budget

end

/-! ## Single-slot application -/

theorem Valid.single [Principle] (v : p.Valid (card B) (card H) 1) :
    ∃ g, Single p B H g := by
  obtain ⟨g,agg⟩ := v.aggregate (B := B) (H := H) (by simp) (by simp)
  refine ⟨g, ?_, ?_⟩
  · intro X Z Y M Y' M' A C _ _ _ _ _ _ _ _ _ T e pick fits sectors ready rich
    rw [← Nat.cast_mul, ← Fintype.card_prod] at sectors
    obtain ⟨_,close,-,reads⟩ := ready_iff.mp (Ready.stack ready)
    exact agg.good e fits sectors
      (close.mono (v.rank_single sectors) (neg_le_neg v.threshold_le)) reads rich
  · intro X Z Y M Y' M' A C _ _ _ _ _ _ _ _ _ T P K w fits sectors cheap ends thin
    rw [← Nat.cast_mul, ← Fintype.card_prod] at sectors
    obtain ⟨_,expands,close⟩ := ends_iff.mp (Ends.stack ends)
    refine agg.terminal fits sectors cheap.degree ?_
      (close.mono (v.rank_single sectors) le_rfl) expands thin
    simpa only [Nat.cast_one, one_mul] using cheap.alphabet

end Slots.Scale

end OAI.NumberTheory.Transcendence.Compiler
