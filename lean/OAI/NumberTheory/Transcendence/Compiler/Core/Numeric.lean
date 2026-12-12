module

public import OAI.NumberTheory.Transcendence.Compiler.Core.Idle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Parameters and bit costs for the Sensor target
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor Real
open Fintype (card)

variable (s : Setup)

abbrev XGrid := s.B → Fin s.k
abbrev YGrid := s.H → Fin s.k
abbrev ZGrid := s.B → Fin (2*s.k)
abbrev Extra := Fin (s.k ^ s.b)

def plus (x y : s.XGrid) : s.ZGrid :=
  fun i => ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩

def bits := logb 2 s.k

abbrev raw : Target where
  I := s.I
  X := s.XGrid
  Y := s.YGrid
  Z := s.ZGrid
  add := s.plus
  γ := s.Λ ^ 8 / s.bits
  ν := (s.b - s.Λ⁻¹ / 2) * s.bits
  τ := (s.h + s.Λ⁻¹ / 8) * s.bits
  C := s.Λ ^ 4
  R := s.R
  L := s.L

abbrev sensor : Target := Idle.target s.Extra s.raw

def inducedGame (G : Defender s.sensor) : Game s.L s.cost := Idle.game s.Extra G.toGame

theorem cardI : (card s.sensor.I : ℝ) = (s.k : ℝ)^s.b * card s.I := by
  simp [sensor, Idle.target, raw, Extra]

theorem cardX : (card s.sensor.X : ℝ) = (s.k : ℝ)^s.b := by
  simp [sensor, Idle.target, raw, XGrid, b]

theorem cardY : (card s.sensor.Y : ℝ) = (s.k : ℝ)^s.h := by
  simp [sensor, Idle.target, raw, YGrid, h]

theorem cardZ : (card s.sensor.Z : ℝ) = (2*(s.k : ℝ))^s.b := by
  simp [sensor, Idle.target, raw, ZGrid, b]

theorem bitX : s.sensor.bitX = s.b * s.bits := by
  rw [Target.bitX, s.cardX, logb_pow]
  rfl

theorem bitY : s.sensor.bitY = s.h * s.bits := by
  rw [Target.bitY, s.cardY, logb_pow]
  rfl

private theorem log2_low : 1/2 ≤ log 2 := by
  have := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at this
  linarith

private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log2_high : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]

private theorem logb_high {x : ℝ} (hx : 0 ≤ log x) : logb 2 x ≤ 2 * log x := by
  rw [logb, div_le_iff₀ log2_pos]
  nlinarith [log2_low]

private theorem rate (w : ℝ) : (2 : ℝ) ^ (w * s.bits) = exp (w * log s.k) := by
  rw [rpow_def_of_pos (by norm_num), bits, logb]
  congr 1
  field_simp [log2_pos.ne']

namespace Valid

variable {s} (v : s.Valid)
include v

theorem slack100 : 100 ≤ s.Λ := by
  have hb : (0 : ℝ) ≤ s.b := by positivity
  have hh : (0 : ℝ) ≤ s.h := by positivity
  linarith [v.slack]

theorem slack1 : 1 ≤ s.Λ := (by norm_num : (1 : ℝ) ≤ 100).trans v.slack100

theorem slack0 : 0 < s.Λ := zero_lt_one.trans_le v.slack1

theorem slack_sum : (s.b : ℝ) + s.h ≤ s.Λ := by linarith [v.slack]

theorem slack_b : (s.b : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_right (by positivity)).trans v.slack_sum

theorem slack_h : (s.h : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_left (by positivity)).trans v.slack_sum

theorem rise {n : ℕ} (hn : 1 ≤ n) : s.Λ ≤ s.Λ^n := by
  simpa using pow_le_pow_right₀ v.slack1 hn

theorem square_big : 10000 ≤ s.Λ^2 := by nlinarith [v.slack100]

theorem log_low {n : ℕ} (hn : n ≤ 100) : s.Λ^n ≤ log s.k :=
  (pow_le_pow_right₀ v.slack1 hn).trans v.size

theorem log_slack : s.Λ ≤ log s.k := (v.rise (by decide)).trans v.size

theorem log_pos : 0 < log s.k := v.slack0.trans_le v.log_slack

theorem k_one : (1 : ℝ) ≤ s.k :=
  (lt_of_not_ge fun e => v.log_pos.not_ge (log_nonpos (by positivity) e)).le

theorem k_pos : (0 : ℝ) < s.k := zero_lt_one.trans_le v.k_one

theorem k_nat : 0 < s.k := by exact_mod_cast v.k_pos

theorem k_log : log s.k ≤ (s.k : ℝ) :=
  (log_le_sub_one_of_pos v.k_pos).trans (sub_le_self _ zero_le_one)

theorem k_slack : s.Λ ≤ s.k := v.log_slack.trans v.k_log

theorem idle_one : (1 : ℝ) ≤ card s.I := by
  let := v.idle
  exact_mod_cast (Fintype.card_pos (α := s.I))

theorem idle_pos : (0 : ℝ) < card s.I := zero_lt_one.trans_le v.idle_one

theorem L_pow {n : ℕ} (hn : n ≤ s.b + 1) : (s.k : ℝ)^n ≤ s.L := by
  apply (pow_le_pow_right₀ v.k_one hn).trans
  apply le_trans _ v.length
  have kp := pow_nonneg v.k_pos.le (s.b+1)
  linarith [log_nonneg v.idle_one]

theorem L_sq : (s.k : ℝ)^2 ≤ s.L :=
  v.L_pow (by have := v.pos; omega)

theorem L_k : (s.k : ℝ) ≤ s.L := by
  simpa using (v.L_pow (n := 1) (by omega))

theorem L_pos : 0 < s.L := v.k_pos.trans_le v.L_k

theorem log_bits : log s.k ≤ s.bits := by
  rw [bits, logb, le_div_iff₀ log2_pos]
  exact mul_le_of_le_one_right v.log_pos.le log2_high

theorem bits_pos : 0 < s.bits := v.log_pos.trans_le v.log_bits

theorem bitI : s.sensor.bitI = s.b * s.bits + logb 2 (card s.I) := by
  rw [Target.bitI, s.cardI, logb_mul (pow_ne_zero _ v.k_pos.ne') v.idle_pos.ne', logb_pow]
  rfl

theorem bitZ : s.sensor.bitZ = s.b + s.sensor.bitX := by
  have log2 : logb 2 2 = 1 := div_self log2_pos.ne'
  rw [Target.bitZ, s.cardZ, logb_pow, logb_mul (by norm_num) v.k_pos.ne',
    log2, mul_add, mul_one, s.bitX]
  rfl

theorem gamma_pos : 0 < s.sensor.γ :=
  div_pos (pow_pos v.slack0 _) v.bits_pos

theorem state : s.sensor.N ≤ s.sensor.L := by
  rw [Target.N, Target.M, v.bitI, s.bitX, s.bitY, ← add_mul]
  have hid := log_nonneg v.idle_one
  have I := logb_high hid
  have bits := v.bits_pos
  have sq := pow_le_pow_right₀ v.k_one (show 2 ≤ s.b + 1 by have := v.pos; omega)
  have B : s.Λ * s.bits ≤ 2 * (s.k : ℝ)^2 := calc
    _ ≤ (s.k : ℝ) * (2 * (s.k : ℝ)) :=
      mul_le_mul v.k_slack
        ((logb_high v.log_pos.le).trans (by gcongr; exact v.k_log))
        bits.le v.k_pos.le
    _ = _ := by ring
  change _ ≤ s.L
  linarith [mul_le_mul_of_nonneg_right v.slack_sum bits.le,
    mul_le_mul_of_nonneg_right v.slack_b bits.le, v.length, sq_nonneg (s.k : ℝ)]

theorem gap : 1000 * s.sensor.C ≤
    s.sensor.γ * (s.sensor.bitX + 2 * s.sensor.bitY - s.sensor.ν - 2 * s.sensor.τ) := by
  rw [s.bitX, s.bitY]
  have f := v.slack0
  have b := v.bits_pos
  simp only
  have cube : 4000 ≤ s.Λ^3 := calc
    _ ≤ s.Λ^2 := le_trans (by norm_num) v.square_big
    _ ≤ _ := pow_le_pow_right₀ v.slack1 (by decide)
  calc
    _ ≤ s.Λ^3 / 4 * s.Λ^4 := by gcongr; linarith
    _ = _ := by field_simp; ring

theorem excess : s.sensor.γ * s.sensor.M ≤ s.sensor.R := by
  have b := v.bits_pos
  rw [Target.M, s.bitX, s.bitY, ← add_mul]
  simp only [R]
  calc
    _ = s.Λ^8 * ((s.b : ℝ) + s.h) := by field_simp
    _ ≤ s.Λ^8 * s.Λ^2 :=
      mul_le_mul_of_nonneg_left (v.slack_sum.trans (v.rise (by decide)))
        (pow_nonneg v.slack0.le _)
    _ = _ := by ring

theorem valid_sensor : s.sensor.Valid where
  idle := by
    have : (0 : ℝ) < card s.sensor.I := by
      rw [s.cardI]
      exact mul_pos (pow_pos v.k_pos _) v.idle_pos
    exact Fintype.card_pos_iff.mp (by exact_mod_cast this)
  read := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  swap := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  inj_left w x y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_right_cancel (m := (w i).val) h)
  inj_right x w y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_left_cancel (n := (x i).val) h)
  expansion := by
    rw [v.bitZ, add_comm]
    exact add_le_add le_rfl (v.slack_b.trans (v.rise (n := 4) (by decide)))
  slope_pos := v.gamma_pos
  slope := by
    rw [show s.sensor.γ = _ / s.bits from rfl, div_le_iff₀ v.bits_pos]
    have low := (v.log_low (n := 9) (by decide)).trans v.log_bits
    have nn := pow_nonneg v.slack0.le 8
    linarith [mul_le_mul_of_nonneg_right v.slack100 nn]
  cells := by
    have hb : (1 : ℝ) ≤ s.b := by exact_mod_cast v.pos
    change 0 ≤ (_ - _) * s.bits
    exact mul_nonneg (by linarith [inv_le_one_of_one_le₀ v.slack1]) v.bits_pos.le
  slants := by
    have := v.slack0
    have := v.bits_pos
    change 0 ≤ (_ + _) * s.bits
    positivity
  slack := by
    change 10 ≤ s.Λ^4
    linarith [v.slack100, v.rise (n := 4) (by decide)]
  gap := v.gap
  slack_le := pow_le_pow_right₀ v.slack1 (by decide : 4 ≤ 10)
  excess := v.excess
  excess_le := (v.log_low (n := 10) (by decide)).trans (v.k_log.trans v.L_k)
  state := v.state
  catalyst := by
    rw [s.cardX]
    exact v.L_pow (by omega)

theorem M_eq : (2 : ℝ)^s.sensor.M = (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.M, rpow_add (by norm_num), Target.bitX, Target.bitY, s.cardX, s.cardY,
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _),
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _), pow_add]

theorem N_eq : (2 : ℝ)^s.sensor.N =
    (s.k : ℝ)^s.b * card s.I * (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.N, rpow_add (by norm_num), Target.bitI, s.cardI, v.M_eq,
    rpow_logb (by norm_num) (by norm_num) (mul_pos (pow_pos v.k_pos _) v.idle_pos)]

theorem budget_sensor :
    card s.Extra * s.budget ≤ s.sensor.rankBudget := by
  have loss : exp (-(s.Λ^12)) ≤ (2 : ℝ)^(-(1000*s.sensor.R)) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp, mul_neg, neg_le_neg_iff]
    change log 2 * (1000 * s.Λ^10) ≤ s.Λ^12
    rw [← mul_assoc, show s.Λ^12 = s.Λ^2 * s.Λ^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [log2_high, v.square_big])
      (pow_nonneg v.slack0.le _)
  rw [budget, Target.rankBudget, sub_eq_add_neg, rpow_add (by norm_num),
    rpow_add (by norm_num), v.N_eq, v.M_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by positivity))
  simp only [Extra, Fintype.card_fin, Nat.cast_pow, two_mul, pow_add]
  apply le_of_eq
  ring

/-! ## Terminal costs -/

private theorem pad {n : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (d : ℕ) (hd : d ≤ s.b) :
    ((s.k : ℝ) + n)^d ≤ exp (2*s.Λ^2) * (s.k : ℝ)^d := by
  have sum : (s.k : ℝ) + n ≤ exp (2*s.Λ) * s.k := by
    calc
      _ ≤ (1 + exp s.Λ) * s.k := by linarith
      _ ≤ _ := by
        rw [two_mul, exp_add]
        have h : 2 ≤ exp s.Λ := by linarith [v.slack1, add_one_le_exp s.Λ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) v.k_pos.le
  refine (pow_le_pow_left₀ (by positivity) sum _).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  have : (d : ℝ) ≤ s.Λ := (Nat.cast_le.mpr hd).trans v.slack_b
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [v.slack0]))
    (by positivity)

private theorem reserve : 100*s.Λ^2 ≤ s.Λ⁻¹ * log s.k := by
  rw [← div_eq_inv_mul, le_div_iff₀ v.slack0]
  have low := v.log_low (n := 4) (by decide)
  linarith [mul_le_mul_of_nonneg_right v.slack100 (pow_nonneg v.slack0.le 3)]

theorem count {n d : ℕ} {g : ℝ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b)
    (hg₀ : 0 ≤ g)
    (hg : g * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)) :
    g * ((s.k : ℝ) + n)^d ≤ (2 : ℝ)^s.sensor.ν := by
  refine (mul_le_mul_of_nonneg_left (v.pad hn d hd) hg₀).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [← exp_add, show s.sensor.ν = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.square_big]

private theorem double : 2 * exp s.Λ ≤ exp (2*s.Λ) := by
  rw [two_mul s.Λ, exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith [v.slack1, add_one_le_exp s.Λ]) (exp_pos _).le

theorem slant : 2 * exp s.Λ * (s.k : ℝ)^s.h ≤ (2 : ℝ)^s.sensor.τ := by
  refine (mul_le_mul_of_nonneg_right v.double (by positivity)).trans ?_
  conv_lhs => rhs; rw [← exp_log v.k_pos, ← exp_nat_mul]
  rw [← exp_add, show s.sensor.τ = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.rise (n := 2) (by decide), v.slack0]

/-- Mass bound using actual slant, not its budget. -/
theorem mass {n d : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b) :
    ((s.k : ℝ)+n)^d *
      ((s.k : ℝ)^(s.b-d) * (exp s.Λ * card s.I * (s.k : ℝ)^s.b)) *
      (2 * exp s.Λ * (s.k : ℝ)^s.h)
      ≤ (2 : ℝ)^(s.sensor.N + s.sensor.C) := by
  have cost : exp (2*s.Λ^2) * exp s.Λ * (2 * exp s.Λ) ≤ (2 : ℝ)^s.sensor.C := by
    refine (mul_le_mul_of_nonneg_left v.double (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, rpow_def_of_pos (by norm_num), exp_le_exp]
    change _ ≤ log 2 * s.Λ^4
    have h4 := pow_nonneg v.slack0.le 4
    linarith [mul_le_mul_of_nonneg_right v.square_big (sq_nonneg s.Λ),
      v.rise (n := 2) (by decide), mul_le_mul_of_nonneg_right log2_low h4]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v.pad hn d hd) (by positivity)) (by positivity)).trans ?_
  rw [rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  rw [v.N_eq, pow_add]
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Nat.sub_add_cancel hd, pow_add]
  apply le_of_eq
  ring

theorem vertical {n : ℕ} (hn : log n ^ 4 ≤ log s.k) :
    2 * √s.sensor.γ * logb 2 n ≤ s.sensor.C ∧ logb 2 n ≤ s.sensor.L := by
  have hn₀ : 0 ≤ log n := by
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · exact log_nonneg (by exact_mod_cast h)
  have a : 16 * log n ^ 2 ≤ log s.k := by
    have low := v.log_low (n := 2) (by decide)
    linarith [sq_nonneg (log n ^ 2 - 16), v.square_big]
  constructor
  · refine (mul_le_mul_of_nonneg_left (logb_high hn₀) (by positivity)).trans ?_
    have c : 0 ≤ s.sensor.C := pow_nonneg v.slack0.le 4
    apply (sq_le_sq₀ (by positivity) c).mp
    rw [mul_pow, mul_pow, sq_sqrt v.gamma_pos.le]
    calc
      _ = s.sensor.γ * (16 * log n ^ 2) := by ring
      _ ≤ s.sensor.γ * s.bits :=
        mul_le_mul_of_nonneg_left (a.trans v.log_bits) v.gamma_pos.le
      _ = _ := by
        change s.Λ ^ 8 / s.bits * s.bits = (s.Λ^4)^2
        rw [div_mul_cancel₀ _ v.bits_pos.ne', ← pow_mul]
  · apply (logb_high hn₀).trans
    apply le_trans _ (v.k_log.trans v.L_k)
    linarith [v.log_slack, v.slack100, sq_nonneg (log n - 1)]

end Valid

/-! ## Good costs -/

def fee (q : ℝ) : ℝ := s.Λ ^ 2 * (s.L + q)

namespace Valid
variable {s} (v : s.Valid) {q : ℝ}
include v

theorem fee_ge (hq : 0 ≤ q) : q ≤ s.fee q := by
  have add : q ≤ s.L + q := le_add_of_nonneg_left v.L_pos.le
  exact add.trans (le_mul_of_one_le_left (hq.trans add) (one_le_pow₀ v.slack1))

theorem coeff_cost (hq : 0 ≤ q) {a r : ℕ} (ha₁ : (a : ℝ) ≤ s.Λ) (hr : r ≤ 3*s.k) :
    a * (r * (2 * ((3*s.k : ℕ) : ℝ) + 1)) ≤ s.fee q := by
  have slack := v.slack0
  have r' : (r : ℝ) ≤ 3*s.k := by exact_mod_cast hr
  push_cast
  calc
    _ ≤ s.Λ * ((3*s.k) * (7*s.k)) := by
      gcongr
      linarith [v.k_one]
    _ = s.Λ * 21 * (s.k : ℝ)^2 := by ring
    _ ≤ s.Λ^2 * (s.L + q) := by
      rw [sq s.Λ]
      gcongr
      · linarith [v.slack100]
      · linarith [v.L_sq]

theorem sample_cost (hq : 0 ≤ q) :
    s.b * (s.k * (2 * ((3*s.k : ℕ) : ℝ) + 2) + ((s.k - 1 : ℕ) : ℝ) * (q / s.k))
      ≤ s.fee q := by
  have slack := v.slack0
  have qk := div_nonneg hq v.k_pos.le
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ s.Λ * (s.k * (8*s.k) + s.k * (q / s.k)) := by
      gcongr
      · exact v.slack_b
      · linarith [v.k_one]
      · omega
    _ = s.Λ * (8 * (s.k : ℝ)^2 + q) := by
      rw [mul_div_cancel₀ _ v.k_pos.ne']
      ring
    _ ≤ s.Λ * (s.Λ * (s.L + q)) := by
      rw [mul_add _ s.L]
      gcongr
      · linarith [v.slack100]
      · exact v.L_sq
      · exact le_mul_of_one_le_left hq v.slack1
    _ = _ := by rw [← mul_assoc, ← sq, fee]

theorem threshold_fee (hq : 0 ≤ q) :
    14 * s.fee q + s.R^100 * s.L ≤ s.threshold q := by
  have big := v.rise (n := 10) (by decide)
  have R₂ : s.Λ ^ 2 ≤ s.R := pow_le_pow_right₀ v.slack1 (by decide)
  have R₁ : 1 ≤ s.R := v.slack1.trans big
  have R₀ := pow_nonneg (zero_le_one.trans R₁) 100
  have le : s.Λ^2 ≤ s.R^100 := by
    apply R₂.trans
    simpa using pow_le_pow_right₀ R₁ (show 1 ≤ 100 by decide)
  have c : 14 * s.Λ^2 + s.R^100 ≤ s.R^101 := calc
    _ ≤ s.R^100 * 15 := by linarith
    _ ≤ s.R^100 * s.R := mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (v.slack100.trans big)) R₀
    _ = _ := (pow_succ _ _).symm
  calc
    _ ≤ (14 * s.Λ^2 + s.R^100) * (s.L + q) := by
      rw [add_mul, mul_assoc, fee]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) R₀)
    _ ≤ _ := mul_le_mul_of_nonneg_right c (add_nonneg v.L_pos.le hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
