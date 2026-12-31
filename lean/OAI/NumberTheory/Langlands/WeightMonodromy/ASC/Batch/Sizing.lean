module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
public import OAI.NumberTheory.Langlands.PadicFractionalPart

/-!
# Scalar estimates for a spill test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Batch

open ArithmeticGeometry.Langlands

open Real Pack

def slack (T : ℝ) := T ^ (-(1/4):ℝ)

def budget (C T dim ratio : ℝ) :=
  log T + 10*C + 16 * (2 * (dim * (ratio + 1)) + 1)

structure Room (ℓ : ℕ) (good : Set Nat.Primes) (T ε : ℝ) : Prop where
  time : 100 ≤ T
  long : 1 ≤ ε*T
  many : T^2 ≤ exp (ε*T)
  log : Real.log ℓ ≤ T^2
  slack : 8 * Real.log (2*ℓ + 5) ≤ (slack T)^2 * (ε*T)
  band : ∀ p ∈ Pack.band (T-1) (T+1), p ∈ good

variable [PeriodRings]

structure Stage (ℓ : ℕ) [Fact ℓ.Prime] where
  X : Interp.Input ℓ
  T : ℝ
  ε : ℝ
  C : ℝ
  hC : 1 ≤ C
  good : Set Nat.Primes
  room : Room ℓ good T ε
  a : Spill ℚ_[ℓ]
  valid : a.Valid (pfrac ℓ) X.s T ε

namespace Stage

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (s : Stage ℓ)

abbrev I := Fin s.a.J
abbrev Y := s.X.ι × s.X.ι
def dim : ℝ := Fintype.card s.Y

def theta := (√s.a.total)⁻¹
def k := ⌈s.a.depth / log ℓ⌉₊
abbrev Q := ℓ^s.k

def L (i : s.I) := ℓ^(s.k - ⌊s.a.g i / log ℓ⌋₊)
def B := budget s.C s.T s.dim (s.a.depth / s.a.total)

instance (i : s.I) : NeZero (s.L i) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩

theorem one_time : 1 ≤ s.T := by linarith [s.room.time]

theorem slack_nn : 0 ≤ slack s.T := rpow_nonneg (by linarith [s.one_time]) _

theorem J_pos : (0 : ℝ) < s.a.J := (exp_pos _).trans_le s.valid.many

theorem neZero_J : NeZero s.a.J := ⟨(Nat.cast_pos.mp s.J_pos).ne'⟩

section
variable (i : s.I)

theorem radix : (0 : ℝ) < s.a.radix i :=
  Nat.cast_pos.mpr (Nat.zero_lt_one.trans (s.valid.radix i))

theorem neZero_radix : NeZero (s.a.radix i) := ⟨(Nat.cast_pos.mp (s.radix i)).ne'⟩

theorem long : 1 ≤ s.a.g i := s.room.long.trans (s.valid.long i)

theorem g_size : s.a.g i ≤ s.a.size i :=
  le_mul_of_one_le_left (by linarith [s.long i]) (Nat.one_le_cast.mpr (s.valid.digits i))

theorem size : 1 ≤ s.a.size i := (s.long i).trans (s.g_size i)

theorem size_total : s.a.size i ≤ s.a.total :=
  Finset.single_le_sum (f := s.a.size) (fun j _ => zero_le_one.trans (s.size j)) (Finset.mem_univ i)

theorem g_total : s.a.g i ≤ s.a.total := (s.g_size i).trans (s.size_total i)

end

theorem time_total : s.T^2 ≤ s.a.total := by
  apply (s.room.many.trans s.valid.many).trans
  calc
    _ = ∑ _ : Fin s.a.J, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => s.size i)

theorem total : 1 ≤ s.a.total := (one_le_pow₀ s.one_time).trans s.time_total

theorem total_pos : 0 < s.a.total := zero_lt_one.trans_le s.total

theorem depth : s.a.total ≤ s.a.depth := by linarith [s.valid.depth, s.total]

theorem depth_pos : 0 < s.a.depth := s.total_pos.trans_le s.depth

theorem theta_pos : 0 < s.theta := inv_pos.mpr (sqrt_pos.mpr s.total_pos)

theorem theta_le : s.theta ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr s.total)

theorem theta_sq : s.theta^2 = s.a.total⁻¹ := by
  rw [theta, inv_pow, sq_sqrt s.total_pos.le]

theorem unit : s.theta^2 * s.a.total = 1 := by
  rw [s.theta_sq, inv_mul_cancel₀ s.total_pos.ne']

theorem comparable (i : s.I) :
    s.theta^2 * s.a.size i ≤ 2 / (s.a.J : ℝ) := by
  have he : s.a.J * s.a.size i ≤ 2 * s.a.total := by
    simp only [Spill.total, Finset.mul_sum]
    calc
      _ = ∑ _ : Fin s.a.J, s.a.size i := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => s.valid.comparable i j)
  rw [le_div_iff₀ s.J_pos, s.theta_sq, mul_assoc, inv_mul_le_iff₀ s.total_pos]
  rwa [mul_comm, mul_comm _ (2 : ℝ)]

theorem Q_pos : (0 : ℝ) < s.Q :=
  Nat.cast_pos.mpr (pow_pos hℓ.out.pos _)

omit [PeriodRings] in
private theorem log_ell : 0 < log ℓ := log_pos (by exact_mod_cast hℓ.out.one_lt)

theorem k_pos : 0 < s.k := Nat.ceil_pos.mpr (div_pos s.depth_pos log_ell)

theorem logQ : s.a.depth ≤ log s.Q := by
  rw [Q, Nat.cast_pow, log_pow, ← div_le_iff₀ log_ell]
  exact Nat.le_ceil _

theorem logQ_upper : log s.Q ≤ s.a.depth + s.a.total := by
  calc
    _ ≤ s.a.depth + log ℓ := by
      rw [Q, Nat.cast_pow, log_pow, ← le_div_iff₀ log_ell, add_div, div_self log_ell.ne']
      exact (Nat.ceil_lt_add_one (div_pos s.depth_pos log_ell).le).le
    _ ≤ _ := by gcongr; exact s.room.log.trans s.time_total

section
variable (i : s.I)

theorem Ldvd : s.L i ∣ s.Q := pow_dvd_pow _ (Nat.sub_le _ _)

theorem L_pos : (0 : ℝ) < s.L i := Nat.cast_pos.mpr (NeZero.pos _)

private theorem log_diff :
    log s.Q - log (s.L i) = ⌊s.a.g i / log ℓ⌋₊ * log ℓ := by
  have h : ⌊s.a.g i / log ℓ⌋₊ ≤ s.k := by
    rw [← Nat.cast_le (α := ℝ)]
    calc
      _ ≤ s.a.g i / log ℓ :=
        Nat.floor_le (div_nonneg (zero_le_one.trans (s.long i)) log_ell.le)
      _ ≤ s.a.depth / log ℓ :=
        div_le_div_of_nonneg_right ((s.g_total i).trans s.depth) log_ell.le
      _ ≤ _ := Nat.le_ceil _
  rw [L, Q, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, Nat.cast_sub h]
  ring


theorem fee : log s.Q - log (s.L i) ≤ s.a.g i := by
  rw [s.log_diff, ← le_div_iff₀ log_ell]
  exact Nat.floor_le (div_nonneg (zero_le_one.trans (s.long i)) log_ell.le)

theorem noise : (s.L i : ℝ) * s.a.radix i ≤ ℓ * (s.Q : ℝ) := by
  have he : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ.out.pos
  rw [← log_le_log_iff (mul_pos (s.L_pos i) (s.radix i)) (mul_pos he s.Q_pos),
    log_mul (s.L_pos i).ne' (s.radix i).ne', log_mul he.ne' s.Q_pos.ne']
  change _ + s.a.g i ≤ _
  have h := Nat.lt_floor_add_one (s.a.g i / log ℓ)
  rw [div_lt_iff₀ log_ell, add_mul, ← s.log_diff] at h
  linarith

theorem tol_pos : 0 < s.a.tol s.T i := exp_pos _

theorem rounding : 1 / (s.Q : ℝ) ≤ s.a.tol s.T i := by
  rw [one_div, Spill.tol, exp_neg, inv_le_inv₀ s.Q_pos (exp_pos _), ← le_log_iff_exp_le s.Q_pos]
  linarith [s.g_total i, s.time_total, s.total, s.valid.depth.trans s.logQ]

theorem motion_scale :
    2 * s.a.tol s.T i * s.Q ≤ exp (-(s.T^2)) * s.L i := by
  have h₂ : log 2 ≤ s.a.g i := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), s.long i]
  have hp := mul_pos (show (0:ℝ) < 2 by norm_num) (s.tol_pos i)
  rw [← log_le_log_iff (mul_pos hp s.Q_pos) (mul_pos (exp_pos _) (s.L_pos i)),
    log_mul hp.ne' s.Q_pos.ne', log_mul (exp_pos _).ne' (s.L_pos i).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (s.tol_pos i).ne', Spill.tol, log_exp, log_exp]
  linarith [s.fee i]

theorem replay_error :
    4 * s.theta^2 * (s.a.digits i * log (2*ℓ + 5)) ≤ (slack s.T / √s.a.J)^2 := by
  have he : log (2*ℓ + 5) ≤ (slack s.T)^2 * s.a.g i / 8 := by
    have hh := s.room.slack.trans (mul_le_mul_of_nonneg_left (s.valid.long i) (sq_nonneg _))
    linarith
  calc
    _ ≤ 4 * s.theta^2 * (s.a.digits i * ((slack s.T)^2 * s.a.g i / 8)) := by gcongr
    _ = (s.theta^2 * s.a.size i) * ((slack s.T)^2 / 2) := by unfold Spill.size; ring
    _ ≤ (2 / s.a.J) * ((slack s.T)^2 / 2) := by gcongr; exact s.comparable i
    _ = _ := by rw [div_pow, sq_sqrt s.J_pos.le]; ring

theorem motion_error :
    64 * s.theta^2 * s.a.digits i * √(exp (-(s.T^2))) ≤ exp (-(10*s.T)) ^ 2 := by
  have h : (s.a.digits i : ℝ) ≤ s.a.total :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (s.long i)).trans (s.size_total i)
  have h₂ : 64 * s.theta^2 * s.a.digits i ≤ exp 64 :=
    calc
      _ ≤ 64 * s.theta^2 * s.a.total := by gcongr
      _ ≤ _ := by rw [mul_assoc, s.unit]; linarith [add_one_le_exp 64]
  apply (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)).trans
  rw [← exp_half, ← exp_add, pow_two (exp _), ← exp_add, exp_le_exp]
  nlinarith [s.room.time]

end

theorem dim_one : 1 ≤ s.dim := Nat.one_le_cast.mpr Fintype.card_pos

theorem min_hot : 1 ≤ s.theta^2 * (s.dim * log s.Q) :=
  calc
    _ = s.theta^2 * (1 * s.a.total) := by rw [one_mul, s.unit]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul s.dim_one (s.depth.trans s.logQ) s.total_pos.le (zero_le_one.trans s.dim_one))
      (sq_nonneg _)

private theorem raw_hot :
    s.theta^2 * (s.dim * log s.Q) ≤ s.dim * (s.a.depth / s.a.total + 1) := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans s.dim_one)
  apply (mul_le_mul_of_nonneg_left s.logQ_upper (sq_nonneg _)).trans_eq
  rw [mul_add, s.unit, s.theta_sq, mul_comm, ← div_eq_mul_inv]

theorem B_log : log s.T ≤ s.B := by
  unfold B budget
  linarith [s.hC, s.min_hot.trans s.raw_hot]

theorem B_fee : 10*s.C ≤ s.B := by
  unfold B budget
  linarith [log_nonneg s.one_time, s.min_hot.trans s.raw_hot]

theorem B_one : 1 ≤ s.B := by linarith [s.B_fee, s.hC]

theorem max_hot : 2 * (s.theta^2 * (s.dim * log s.Q)) + 1 ≤ s.B^2/16 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  apply le_trans _ (show s.B ≤ s.B^2 by nlinarith [s.B_one])
  unfold B budget
  linarith [log_nonneg s.one_time, s.hC, s.raw_hot]

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Batch
