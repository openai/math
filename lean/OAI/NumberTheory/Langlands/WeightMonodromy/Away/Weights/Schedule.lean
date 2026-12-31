module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Circuit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rate

/-!
# Band schedule and scales

T log-prime scale. n strips of slope bands, separated at gaps linear in T
(tiny coefficient depending on n,tolerance δ). Each strip has one low,
d+1 high sides. Most error tolerances are exponentially small;
vertical matching errors tend to zero because of the gaps.

Scales common to all strips:
* width H = exp(T/8), degree 1/H
* overhead R = T², tolerance exp(-T/20)
* walk parameter scale T = ⌈exp(T/10000)⌉.

The δ parameter here bounds the range of log-primes involved (not an error tolerance).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Real Filter

structure Schedule where
  n : ℕ
  d : ℕ
  L : ℝ
  δ : ℝ
  hn : 2 ≤ n
  hL : 0 < L
  hδ : 0 < δ

namespace Timing

def width (T : ℝ) := exp (1/8*T)
def degree (T : ℝ) := (width T)⁻¹
def R (T : ℝ) := T^2
def τ (T : ℝ) := exp (-1/20*T)

lemma unit (T : ℝ) : width T * degree T = 1 := mul_inv_cancel₀ (exp_pos _).ne'

abbrev Exponent := Rate (M := ℝ) atTop id

lemma affine (a : ℝ) : Exponent (fun T => exp (a*T)) a := by
  simpa using Rate.exp_lin tendsto_id a 0

lemma width_exp : Exponent width (1/8) := affine _
lemma degree_exp : Exponent degree (-(1/8)) := width_exp.inv
lemma τ_exp : Exponent τ (-1/20) := affine _

lemma scale_exp : Exponent (fun T => (scale T : ℝ)) (1/10000) := by
  simpa only [one_div_mul_eq_div, scale] using (affine (1/10000)).ceil (by norm_num)

lemma R_exp : Exponent R 0 :=
  ((Rate.scale tendsto_id).pow 2).change_rate (mul_zero _)

lemma R_tendsto : Tendsto R atTop atTop :=
  tendsto_pow_atTop (by decide : 2 ≠ 0)

/-- Overhead covers linear costs. -/
lemma covers (a b : ℝ) : ∀ᶠ T in atTop, a*T+b ≤ R T := by
  filter_upwards [eventually_ge_atTop (a+1), eventually_ge_atTop b,
    eventually_ge_atTop 0] with T ha hb ht
  unfold R
  nlinarith

lemma precision_le (r : ℝ) (hr : 0 < r) :
    ∀ᶠ T in atTop, (precision r T : ℝ) ≤ r*T + 1 := by
  filter_upwards [scale_exp.tendsto.eventually (ge_mem_nhds (by norm_num : (1/10000:ℝ) < 1)),
    eventually_gt_atTop 0] with T h ht
  have b : log (scale T) ≤ T := (div_le_one ht).mp h
  unfold precision
  calc
    _ ≤ (⌈r*T⌉₊ : ℝ) := by gcongr
    _ ≤ _ := (Nat.ceil_lt_add_one (by positivity)).le

/-- Incidence error is far smaller than needed for graph accuracy. -/
lemma accurate (A : ℝ) (k : ℕ) (ha : 0 < A) :
    ∀ᶠ T in atTop, A * (R T ^ k * τ T) ≤ ((scale T : ℝ)^16)⁻¹ :=
  (((R_exp.pow k).mul τ_exp).cmul ha).le (scale_exp.pow 16).inv (by simp; norm_num)

end Timing
open Timing

namespace Schedule

variable (s : Schedule)

abbrev ID := BandID s.n s.d
abbrev Row := Fin s.n
abbrev Col := Fin (s.d+1)

def gap := min (1/100) (s.δ/4) / ((s.n:ℝ)+1)
lemma gap_pos : 0 < s.gap := by unfold gap; have := s.hδ; positivity

def off (i : s.Row) : ℝ := s.gap * i.val
lemma off_nonneg (i : s.Row) : 0 ≤ s.off i :=
  mul_nonneg s.gap_pos.le (by positivity)

lemma off_le (i : s.Row) : s.off i ≤ min (1/100) (s.δ/4) := calc
  _ ≤ s.gap * ((s.n:ℝ)+1) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le.trans (Nat.le_add_right ..)) s.gap_pos.le
  _ = _ := div_mul_cancel₀ _ (by positivity)

lemma off_gap {i j : s.Row} (h : i < j) : s.off i + s.gap ≤ s.off j := by
  rw [off,off, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) s.gap_pos.le

/-- Endpoints of low/high sides; other endpoint smaller by 2L or L, respectively. -/
def x (T : ℝ) (i : s.Row) := -(s.off i * T)
def y (T : ℝ) (b : s.ID) := s.x T b.1 - timeAt s.L T b.2

/-- Low/high orders on full-label meshes. -/
def w (T : ℝ) (i : s.Row) :=
  degree T / (exp (s.x T i) - exp (s.x T i - 2*s.L))
def u (T : ℝ) := width T / s.L

lemma x_exp (i) : Exponent (fun T => exp (s.x T i)) (-s.off i) := by
  simpa only [neg_mul, x] using affine (-s.off i)

lemma y_exp (b) : Exponent (fun T => exp (s.y T b)) (-s.off b.1 - 1) :=
  (Rate.exp_lin tendsto_id _ (-(s.L*(b.2:ℝ)))).congr (.of_forall (fun T => by
    simp only [id_eq, y, x, timeAt]; ring_nf)) rfl

lemma y_lo_exp (b) :
    Exponent (fun T => exp (s.y T b - s.L)) (-s.off b.1 - 1) :=
  ((s.y_exp b).cmul (exp_pos (-s.L))).congr (.of_forall (fun _ => by
    dsimp only; rw [← exp_add]; ring_nf)) rfl

lemma u_exp : Exponent s.u (1/8) :=
  (width_exp.div (Rate.const tendsto_id s.hL)).change_rate (sub_zero _)

lemma w_exp (i) : Exponent (fun T => s.w T i) (-(1/8)+s.off i) := by
  have p : 0 < 1 - exp (-(2*s.L)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [s.hL]))
  refine (degree_exp.div ((s.x_exp i).cmul p)).congr (.of_forall (fun _ => ?_)) (by ring)
  dsimp only
  rw [w, sub_mul, one_mul, ← exp_add]
  ring_nf

end Schedule

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
