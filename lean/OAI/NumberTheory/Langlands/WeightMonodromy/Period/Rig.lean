module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Compass
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock
public import OAI.NumberTheory.Langlands.LFieldLocal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Scale
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Fixed choices and sparse scales with a Compass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Real Sparse

structure Rig (c : Challenge) where
  cp : Compass c.P
  α : ClosureHom ℚ ℚ_[c.P.p]
  sq : cp.emb.LocalSquare c.P.loc α c.P.base
  anchor : Nat.Primes
  large : 29 ≤ anchor.val
  good : anchor ∉ cp.bad

namespace Rig

variable {c : Challenge} (r : Rig c)

def bad := insert r.anchor r.cp.bad
abbrev base := r.cp.base
abbrev coarse := r.base.visible r.α
abbrev f := r.coarse.inertiaDeg ℚ
def span : ℝ := r.f * log c.P.p
def cells : ℕ := ⌈16 * r.span⌉₊
def rate : ℝ := r.span / r.base.d

variable (t : ℕ)

-- Label precision and visible place
abbrev K := r.cp.field (t^101)
abbrev v := (r.K t).visible r.α

theorem le : r.base ≤ r.K t := r.cp.le _

-- Arithmetic scales
def T : ℝ := (t:ℝ)^150
def amp (_r : Rig c) (t : ℕ) : ℕ := c.P.p ^ (t^30)
def A : ℝ := r.amp t
def H : ℝ := r.A t * r.rate
def start : ℝ := 100 * log (r.A t)
def y (j : ℕ) : ℝ := r.start t + j * log c.P.Q
def k : ℕ := (r.v t).relE (r.le t) / r.amp t ^ 10

-- Constants
theorem prime (c : Challenge) : (2 : ℝ) ≤ c.P.p :=
  Nat.ofNat_le_cast.mpr (Fact.out (p := c.P.p.Prime)).two_le

theorem res (c : Challenge) : (1 : ℝ) < c.P.Q :=
  Nat.one_lt_cast.mpr (one_lt_resCard _)

theorem span_pos : 0 < r.span :=
  mul_pos (Nat.cast_pos.mpr (r.coarse.inertiaDeg_pos ℚ)) (log_pos (one_lt_two.trans_le (prime c)))

theorem cells_pos : 0 < r.cells :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num) r.span_pos)

theorem fine : r.span / r.cells ≤ 1 / 16 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr r.cells_pos)]
  have : 16 * r.span ≤ (r.cells : ℝ) := Nat.le_ceil _
  linarith

theorem rate_pos : 0 < r.rate := div_pos r.span_pos (Nat.cast_pos.mpr r.base.d_pos)

theorem amp_pos : 0 < r.amp t := pow_pos (Fact.out (p := c.P.p.Prime)).pos _

theorem A_one : 1 ≤ r.A t := Nat.one_le_cast.mpr (r.amp_pos t)

theorem A_pos : 0 < r.A t := zero_lt_one.trans_le (r.A_one t)

theorem A_eq : r.A t = (c.P.p : ℝ) ^ (t^30) := by rw [A, amp, Nat.cast_pow]

theorem A_log : log (r.A t) = (t:ℝ)^30 * log c.P.p := by rw [r.A_eq, log_pow, Nat.cast_pow]

theorem H_pos : 0 < r.H t := mul_pos (r.A_pos t) r.rate_pos

def denom : ℕ+ := ⟨r.amp t ^ 95, pow_pos (r.amp_pos t) _⟩

theorem inv_denom : ((r.denom t).val : ℝ)⁻¹ = 1 / r.A t ^ 95 := by simp [denom,A]

theorem start_nonneg : 0 ≤ r.start t :=
  mul_nonneg (by norm_num) (log_nonneg (r.A_one t))

theorem start_le (j) : r.start t ≤ r.y t j :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_pos (res c)).le)

theorem exp_start : exp (r.start t) = r.A t ^ 100 := by
  unfold start
  rw [← exp_log (r.A_pos t), log_exp, ← exp_nat_mul]
  norm_num

theorem exp_y (j) : exp (r.y t j) = r.A t ^ 100 * (c.P.Q : ℝ) ^ j := by
  rw [y, exp_add, r.exp_start, exp_nat_mul, exp_log (zero_lt_one.trans (res c))]

theorem tick_le : (t : ℝ) ≤ T t := by
  unfold T
  exact_mod_cast (Nat.le_self_pow (by decide : 150 ≠ 0) t)

structure Ready : Prop where
  tick : 100 ≤ (t : ℝ)
  anchor : logPrime r.anchor ≤ T t
  bad : (r.bad.card : ℝ) ≤ T t
  low : lowOrder r.base ≤ T t
  cells : (r.cells : ℝ) ≤ T t
  cost : log (NumberField.rootDiscr (r.K t)) ≤ T t
  contact : log c.P.p + log (r.K t).d ≤ T t / 2
  clear : ∃ n : ℕ, (r.K t).d ≤ c.P.p ^ n ∧ 100 * (n + 2 : ℝ) ≤ (t:ℝ)^200
  height (s) : c.height t s ≤ t^101
  dvd : r.amp t ^ 10 ∣ (r.v t).relE (r.le t)
  big : T t ^ 1024 ≤ r.A t
  width : T t ^ 1024 ≤ r.H t
  rate : r.rate ≤ r.A t
  shift : r.y t (c.J t) + r.span ≤ T t
  span : exp r.span ≤ r.A t
  reach : log r.cp.C + (c.P.α : ℝ) * (r.start t + r.span + 1 / 16) ≤
    (t : ℝ) ^ 70 * log c.P.p

end Rig

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
