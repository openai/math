module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Dial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Scale

/-!
# Jordan schedule: one scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real

/-- Absolute critical exponent. Makes even the polynomially-large meshes
deep enough for sparse incidence. -/
def D : ℕ := (128 * 20 * 10000) * 2

def R (t : ℕ) : ℝ := t ^ 128
def T (t : ℕ) : ℝ := R t ^ 20

variable (b : Base)

def L : ℝ := log (b.p.val : ℝ)
def span : ℝ := b.v.inertiaDeg ℚ * L b
def cuts : ℕ := ⌈16 * span b⌉₊

def Y (t : ℕ) : ℝ := exp (critical D t * L b)

lemma y_pos (t : ℕ) : 0 < Y b t := exp_pos _

lemma y_eq (t : ℕ) : Y b t = (b.p.val : ℝ) ^ critical D t := by
  rw [Y, L, exp_nat_mul, exp_log (by exact_mod_cast b.p.property.pos)]

/-- Fixed constants made tiny compared with scale. -/
structure Plenty (t : ℕ) : Prop where
  large : 1000 ≤ t
  crit : D ≤ t
  span_le : span b ≤ R t
  span_exp : exp (span b) ≤ R t
  L_le : L b ≤ R t
  cuts_le : (cuts b : ℝ) ≤ R t
  degree : 2 * (b.K.d : ℝ) ≤ R t
  coeff : (2 * (b.K.d : ℝ)) * L b ≤ R t

structure Scale (t : ℕ) (H M : ℝ) : Prop extends Plenty b t where
  size : Sparse.Size (T t) H M
  max : H ≤ T t ^ 2048
  taps : T t ^ 4096 ≤ M

variable {b} {t s : ℕ}

lemma R_mono (h : t ≤ s) : R t ≤ R s := by unfold R; gcongr

lemma T_mono (h : t ≤ s) : T t ≤ T s := by unfold T R; gcongr

lemma t_le_r (h : 1 ≤ (t : ℝ)) : t ≤ R t := le_self_pow₀ h (by decide)

lemma r_le_t (h : 1 ≤ R t) : R t ≤ T t := le_self_pow₀ h (by decide)

lemma r_pow_le (h : 1 ≤ R t) {n : ℕ} (hn : n ≤ 20) : R t ^ n ≤ T t :=
  pow_le_pow_right₀ h hn

namespace Plenty

variable (p : Plenty b t)
include p

lemma large' : 1000 ≤ (t : ℝ) := by exact_mod_cast p.large

lemma t_one : 1 ≤ (t : ℝ) := le_trans (by norm_num) p.large'

lemma t_le : t ≤ R t := t_le_r p.t_one

lemma r_large : 1000 ≤ R t := p.large'.trans p.t_le

lemma r_one : 1 ≤ R t := p.t_one.trans p.t_le

lemma r_pos : 0 < R t := zero_lt_one.trans_le p.r_one

lemma r_le : R t ≤ T t := r_le_t p.r_one

lemma T_one : 1 ≤ T t := p.r_one.trans p.r_le

lemma T_pos : 0 < T t := zero_lt_one.trans_le p.T_one

lemma t_sq : (t : ℝ)^2 ≤ R t := pow_le_pow_right₀ p.t_one (by decide)

lemma critical_le : critical D t ≤ t ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul p.crit (Nat.log_le_self ..)

lemma y_large : T t ^ 10000 ≤ Y b t := by
  have log_one : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide)
    (le_trans (by decide) p.large)
  have back : t ≤ 2 ^ (2 * Nat.log 2 t) :=
    le_trans (Nat.lt_pow_succ_log_self (by decide) t).le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [y_eq, critical, D, mul_assoc, mul_comm (128*20*10000 : ℕ), pow_mul]
  rw [T, R, ← pow_mul, ← pow_mul]
  have lift : (t : ℝ) ≤ (b.p.val : ℝ) ^ (2 * Nat.log 2 t) := by
    exact_mod_cast le_trans back (Nat.pow_le_pow_left b.p.property.two_le _)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) lift _

end Plenty

namespace Scale

variable {H M : ℝ} (p : Scale b t H M)
include p

lemma T_le : T t ≤ H := le_trans (le_self_pow₀ p.T_one (by decide)) p.size.H_min

lemma wide : 1 ≤ H := p.T_one.trans p.T_le

lemma pos : 0 < H := zero_lt_one.trans_le p.wide

/-- The pitch for altitude and offset rounding is `(H/Y)/R^5`. -/
def dial (p : Scale b t H M) : Dial where
  R := t ^ 128
  large := by
    have : (8 : ℝ) ≤ (t : ℝ) ^ 128 := le_trans (by norm_num) p.r_large
    exact_mod_cast this
  u := (H / Y b t) / R t ^ 5
  pos := div_pos (div_pos p.pos (y_pos ..)) (pow_pos p.r_pos _)

lemma r : p.dial.r = R t := by rw [Dial.r, dial]; exact Nat.cast_pow ..

lemma γ : p.dial.γ = (R t)⁻¹ := by rw [Dial.γ, p.r]

lemma pitch : H / Y b t = R t ^ 5 * p.dial.u :=
  (mul_div_cancel₀ _ (pow_pos p.r_pos 5).ne').symm

lemma step : H / Y b t = p.dial.step * R t ^ 2 := by
  rw [p.pitch, Dial.step, p.r]
  ring

lemma thick : p.dial.thick = (H / Y b t) * R t ^ 4 := by
  rw [Dial.thick, p.r, p.pitch]
  ring

lemma thick_small : p.dial.thick * T t ^ 2 ≤ 1 := by
  rw [p.thick, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (y_pos ..)]
  calc
    _ ≤ T t ^ 2048 * T t * T t ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul p.max (r_pow_le p.r_one (by decide)) (pow_nonneg p.r_pos.le _)
        (pow_nonneg p.T_pos.le _)) (sq_nonneg _)
    _ ≤ T t ^ 10000 := by rw [← pow_succ, ← pow_add]; exact pow_le_pow_right₀ p.T_one (by decide)
    _ ≤ Y b t := p.y_large

lemma thick_one : p.dial.thick ≤ 1 :=
  le_trans (le_mul_of_one_le_right p.dial.thick_pos.le (one_le_pow₀ p.T_one)) p.thick_small

lemma separates {H' M' : ℝ} (q : Scale b s H' M') (le : t ≤ s)
    (hy : Y b t ≤ T s) : q.dial.thick ≤ p.dial.step := by
  rw [← mul_le_mul_iff_left₀ (pow_pos p.r_pos 2), ← p.step,
      le_div_iff₀ (y_pos ..), mul_assoc]
  have : R t ^ 2 ≤ T s := (r_pow_le p.r_one (by decide)).trans (T_mono le)
  have sq : R t ^ 2 * Y b t ≤ T s ^ 2 := by
    rw [pow_two (T s)]
    exact mul_le_mul this hy (y_pos ..).le q.T_pos.le
  exact (mul_le_mul_of_nonneg_left sq q.dial.thick_pos.le).trans
    (q.thick_small.trans p.wide)

lemma tol : 1000 * p.dial.γ ≤ ((t : ℝ) ^ 100)⁻¹ := by
  rw [p.γ, mul_inv_le_iff₀ p.r_pos, le_inv_mul_iff₀ (pow_pos (zero_lt_one.trans_le p.t_one) _)]
  calc
    _ ≤ (t : ℝ)^100 * t := mul_le_mul_of_nonneg_left p.large' (by positivity)
    _ ≤ R t := by rw [← pow_succ]; exact pow_le_pow_right₀ p.t_one (by decide)

end Scale

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
