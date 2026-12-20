module
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elementary logic for the mist solver. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Mist.Rule

open Real (log exp)

variable (x y z : ℝ)

lemma log_z : x = 0 → log x = 0 := by simp +contextual

def sign (m : Bool) (x : ℝ) : Prop := cond m (x ≤ 0) (0 ≤ x)

variable (m : Bool)

lemma bridge_nn : sign m (x-y) → sign m y → sign m x := by
  cases m <;> simp [sign] <;> intros <;> linarith

lemma bridge_np : sign m (x-y) → ¬sign (!m) y → ¬sign (!m) x := by
  cases m <;> simp [sign] <;> intros <;> linarith

lemma bridge_pn : ¬sign (!m) (x-y) → sign m y → ¬sign (!m) x := by
  cases m <;> simp [sign] <;> intros <;> linarith

lemma bridge_l : sign m (x-y) → ¬ sign (!m) y → 0 ≤ log x - log y := by
  cases m <;> simp [sign]
  · exact fun e h => Real.log_le_log h e
  · rw [←Real.log_neg_eq_log x,←Real.log_neg_eq_log y]
    exact fun e h => Real.log_le_log (neg_pos.mpr h) (neg_le_neg e)

lemma bridge_s : ¬sign (!m) (x-y) → ¬ sign (!m) y → ¬ log x - log y ≤ 0 := by
  cases m <;> simp [sign]
  · exact fun e h => Real.log_lt_log h e
  · rw [←Real.log_neg_eq_log x,←Real.log_neg_eq_log y]
    exact fun e h => Real.log_lt_log (neg_pos.mpr h) (neg_lt_neg e)

lemma bridge_lr : sign (!m) (x-y) → ¬ sign (!m) x → log x - log y ≤ 0 := by
  intro hs hx
  have h : sign m (y-x) := by cases m <;> simpa [sign] using hs
  linarith [bridge_l y x m h hx]

lemma bridge_sr : ¬sign m (x-y) → ¬ sign (!m) x → ¬ 0 ≤ log x - log y := by
  intro hs hx
  have h : ¬sign (!m) (y-x) := by cases m <;> simpa [sign] using hs
  linarith [bridge_s y x m h hx]

lemma bridge_eq : x-y = 0 → log x - log y = 0 :=
  fun h => by rw [sub_eq_zero.mp h,sub_self]

lemma log_mul : x*y = z → ¬z=0 → log x + log y - log z = 0 := by
  rintro rfl h
  rw [Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), sub_self]

lemma log_inv : log x⁻¹ + log x = 0 := by simp

lemma log_pow (n : ℕ) : 1 • log (x^n) = n • log x := by simp [Real.log_pow]

lemma pow_zero : x^0-1=0 := by simp

lemma exp_pos : ¬ exp x ≤ 0 := (Real.exp_pos x).not_ge

lemma sqrtn : 0 ≤ √x := Real.sqrt_nonneg x

lemma sqrtz : √x = 0 ↔ x ≤ 0 :=
  ⟨fun h => not_lt.mp fun hp => (Real.sqrt_pos_of_pos hp).ne' h, Real.sqrt_eq_zero_of_nonpos⟩

lemma sqrt_sq : 0 ≤ x → (√x)^2 - x = 0 := fun h => by rw [Real.sq_sqrt h,sub_self]

lemma log_neg : log (-x) = log x := Real.log_neg_eq_log _

lemma neg_sign : sign m (-x) ↔ sign (!m) x := by cases m <;> simp [sign]

lemma log_two_lower : ¬(100000 • log 2 - 69314 • (1:ℝ)) ≤ 0 := by
  norm_num
  linarith [Real.log_two_gt_d9]
lemma log_two_upper : ¬0 ≤ (100000 • log 2 - 69315 • (1:ℝ)) := by
  norm_num
  linarith [Real.log_two_lt_d9]

lemma log_two_pos : ¬log 2 ≤ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).not_ge

lemma log_lower (n p m : ℕ) (h : decide (2^m < (n+2)^p) = true) :
    ¬(p • log ((n+2 : ℕ) : ℝ) - m • log 2) ≤ 0 := by
  simpa [Real.log_pow] using Real.log_lt_log (by positivity : (0:ℝ) < 2^m)
    (show (2:ℝ)^m < ((n+2 : ℕ):ℝ)^p by exact_mod_cast of_decide_eq_true h)

lemma log_upper (n p m : ℕ) (h : decide ((n+2)^p < 2^m) = true) :
    ¬0 ≤ p • log ((n+2 : ℕ) : ℝ) - m • log 2 := by
  simpa [Real.log_pow] using Real.log_lt_log (by positivity)
    (show ((n+2 : ℕ):ℝ)^p < (2:ℝ)^m by exact_mod_cast of_decide_eq_true h)

lemma log_factor (n r : ℕ) :
    log ((n+2 : ℕ):ℝ) + log ((r+2 : ℕ):ℝ) =
      log (((n+2)*(r+2) : ℕ):ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma log_power (n k : ℕ) :
    1 • log (((n+2)^k : ℕ):ℝ) = k • log ((n+2 : ℕ):ℝ) := by
  rw [Nat.cast_pow, log_pow]

lemma nat_one : ((1:ℕ):ℝ) - 1 = 0 := by simp
lemma nat_zero : ((0:ℕ):ℝ) = 0 := by simp

lemma pos_nat (n : ℕ) : ¬ ((n+2:ℕ):ℝ) ≤ 0 := by push Not; positivity

lemma log_pos_nat (n : ℕ) : ¬ log ((n+2:ℕ):ℝ) ≤ 0 := by
  push Not; apply Real.log_pos; exact_mod_cast (by omega : 1 < n+2)

def scale (n : ℕ) (x : ℝ) := n • x
lemma scale_row (n : ℕ) : 1 • scale n x = n • x := one_smul _ _

lemma scaleLeft (n : ℕ) :
    ((n:ℝ)*y = z) → 1 • z = n • y := by rintro rfl; simp

lemma scaleRight (n : ℕ) :
    (x*(n:ℝ) = z) → 1 • z = n • x := by rintro rfl; simp [mul_comm]

lemma scaleDiv (n : ℕ) :
    (n+2) • (x / ((n+2:ℕ):ℝ)) = 1 • x := by
  rw [one_smul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

lemma oneLeft : (1*y = z) → z = y := by rintro rfl; simp
lemma oneRight : (x*1 = z) → z = x := by rintro rfl; simp
lemma divOne : x/1 = x := by simp

def nat (n : ℕ) : ℝ := n
def absR (x : ℝ) := |x|

lemma diff_eq : x = y → x-y=0 := sub_eq_zero.mpr

lemma eq_sign : x = y → (sign m x ↔ sign m y) := by rintro rfl; rfl
lemma eq_log : x = y → log x = log y := congrArg log

end OAI.NumberTheory.RankCircuits.Mist.Rule
