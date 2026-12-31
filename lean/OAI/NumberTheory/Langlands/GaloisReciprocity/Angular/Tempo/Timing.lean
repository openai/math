module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Parameters and scales for angular synthesis

Quantitative, with working constants deliberately quite oversized.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

namespace Tempo

variable {c : Tempo}


/-- Price exponent, slow accuracy constant, minimum reciprocal
accuracy, and required depth coefficient. Used at the through-tiles
stage (before resizing for chamber). -/
def k (c : Tempo) : ℕ := c.m ^ 1000000

def M (c : Tempo) : ℝ := c.m

/-- Fast unit at index i. In accuracy statements, positive i means
large; negative i means tiny. -/
def z (c : Tempo) (i : ℤ) : ℝ := c.q ^ i

/-- Roominess of working values. -/
structure Big (c : Tempo) : Prop where
  start : 10 ^ 30 ≤ c.M
  dpos : 0 < c.d
  d : c.d ≤ c.m
  r : c.r ≤ c.m
  T : c.M ^ 2000000 ≤ c.T

def Plan.Deep (p : c.Plan) : Prop := DeepRange c.k c.T p.n p.N p.J

lemma cast_k (c : Tempo) : (c.k : ℝ) = c.M ^ 1000000 := by
  unfold k M
  push_cast
  rfl

lemma q_pos (c : Tempo) : 0 < c.q := exp_pos _

lemma log_q (c : Tempo) : log c.q = c.M ^ 10 * c.T := log_exp _

lemma z_pos (c : Tempo) (i : ℤ) : 0 < c.z i := zpow_pos c.q_pos _

lemma z_zero (c : Tempo) : c.z 0 = 1 := zpow_zero _

lemma z_one (c : Tempo) : c.z 1 = c.q := zpow_one _

lemma z_exp (c : Tempo) (j : ℤ) : c.z j = exp (j * (c.M ^ 10 * c.T)) := by
  rw [← c.log_q, ← log_zpow]
  exact (exp_log (c.z_pos j)).symm

namespace Big
variable (h : c.Big)
include h

lemma m_one : 1 ≤ c.M := by tropical [h.start]
lemma Mpos : 0 < c.M := zero_lt_one.trans_le h.m_one
lemma kpos : 0 < c.k := pow_pos (Nat.cast_pos.mp h.Mpos) _
lemma k_one : (1:ℝ) ≤ c.k := by tropical [c.cast_k, h.start]

lemma large : (c.k : ℝ)^2 ≤ c.T := by tropical [h.T, h.Mpos, c.cast_k]
lemma huge : (c.k : ℝ) ≤ c.T := by tropical [h.large, h.k_one]
lemma T_one : 1 ≤ c.T := h.k_one.trans h.huge
lemma Tpos : 0 < c.T := zero_lt_one.trans_le h.T_one

lemma L_top : c.T ≤ c.L := by
  tropical unfold [L, M] [h.start, h.Tpos]

lemma Lpos : 0 < c.L := h.Tpos.trans_le h.L_top

lemma horizon_top : c.T ≤ c.horizon := by
  tropical unfold [horizon, M] [h.start, h.Tpos]

lemma exp_q : exp c.T ≤ c.q :=
  exp_le_exp.mpr (by tropical unfold [M] [h.start, h.Tpos])

lemma Tq : c.T ≤ c.q := (add_one_le_exp c.T |>.trans' (by linarith)).trans h.exp_q

lemma q_one : 1 ≤ c.q := h.T_one.trans h.Tq

/-- Basic stock of scalar bounds, for use in estimates by `tropical`. -/
lemma stock :
    10 ^ 30 ≤ c.M ∧ c.M ^ 2000000 ≤ c.T ∧ c.T ≤ exp c.T ∧ exp c.T ≤ c.q :=
  ⟨h.start, h.T, le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp c.T), h.exp_q⟩

lemma speed : c.z 1000000000000 ≤ exp c.L := by
  rw [z_exp, exp_le_exp]
  tropical unfold [L, M] [h.start, h.Tpos]

lemma gap : exp (-c.P) ≤ c.z (-1000000000000) := by
  rw [z_exp, exp_le_exp]
  push_cast
  rw [neg_mul, neg_le_neg_iff]
  have e : c.T ≤ exp c.T := h.stock.2.2.1
  have ep := exp_nat_mul c.T 3
  push_cast at ep
  rw [P, ep]
  tropical unfold [M] [h.start, h.T, e]

lemma P_one : 1 ≤ c.P := one_le_exp (by tropical [h.Tpos])

lemma P_budget : (2 * c.P * exp c.T) ^ c.m ≤ c.q := by
  calc
    _ ≤ exp (5*c.T) ^ c.m := by
      gcongr
      · unfold P; positivity
      · rw [P, show 5 * c.T = c.T + 3 * c.T + c.T by ring, exp_add, exp_add]
        tropical [h.stock]
    _ ≤ _ := by
      rw [← exp_nat_mul, q, exp_le_exp]
      tropical unfold [M] [h.start, h.Tpos]

lemma Pq : c.P ≤ c.q := exp_le_exp.mpr (by tropical unfold [M] [h.start, h.Tpos])

end Big


namespace Plan

/-- Information scale in the thermometer. -/
def width (p : c.Plan) : ℝ := p.J * log p.N

/-- Slow error unit. -/
def error (p : c.Plan) : ℝ := √(c.T / log p.N)

lemma u_eq (p : c.Plan) : p.u = 1 / √p.width := rfl

variable (p : c.Plan) (hT : 1 ≤ c.T)

lemma Jpos : 0 < p.J := p.ok.nonempty
lemma J_one : (1:ℝ) ≤ p.J := by exact_mod_cast p.Jpos
lemma T_n : c.T ≤ log p.n := by simpa using p.ok.ylarge
lemma n_T : log p.n ≤ exp c.T := p.ok.ymax
lemma T_N : c.T ≤ log p.N := by simpa using p.ok.large
lemma width_T : p.width ≤ exp c.T := p.ok.max

include hT

lemma log_n_one : 1 ≤ log p.n := hT.trans p.T_n
lemma log_N_one : 1 ≤ log p.N := hT.trans p.T_N
lemma log_n_pos : 0 < log p.n := zero_lt_one.trans_le (p.log_n_one hT)
lemma log_N_pos : 0 < log p.N := zero_lt_one.trans_le (p.log_N_one hT)
lemma n_large : 1 < p.n := by
  exact_mod_cast (log_pos_iff (by positivity)).mp (p.log_n_pos hT)
lemma N_large : 1 < p.N := by
  exact_mod_cast (log_pos_iff (by positivity)).mp (p.log_N_pos hT)

lemma N_width : log p.N ≤ p.width := by
  tropical unfold [width] [p.J_one, p.log_N_pos hT]

lemma width_one : 1 ≤ p.width := (p.log_N_one hT).trans (p.N_width hT)
lemma width_pos : 0 < p.width := zero_lt_one.trans_le (p.width_one hT)

lemma u_pos : 0 < p.u := one_div_pos.mpr (sqrt_pos.mpr (p.width_pos hT))

lemma u_le : p.u ≤ 1 := by tropical [p.width_one hT, p.u_eq]

lemma error_pos : 0 < p.error :=
  sqrt_pos.mpr (div_pos (zero_lt_one.trans_le hT) (p.log_N_pos hT))

lemma lower : (exp c.T)⁻¹ ≤ p.error := by
  tropical unfold [error] [hT, p.T_N, p.N_width hT, p.width_T]

omit hT

namespace Deep
variable {p} (hp : p.Deep) (h : c.Big)
include hp h

lemma scale : Scale c.L p.N p.n p.J := by
  have step : 2000 * c.L ≤ c.k * c.T := by
    tropical unfold [L, M] [h.start, h.Tpos, c.cast_k]
  refine ⟨?_, ?_, ?_⟩
  · rw [← exp_nat_mul, ← le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos _))]
    push_cast; exact step.trans hp.large
  · rw [← exp_nat_mul, ← le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos _))]
    push_cast; exact step.trans hp.ylarge
  · refine le_trans ?_ (exp_le_exp.mpr h.L_top)
    tropical unfold [width] [p.J_one, p.log_N_one h.T_one, p.width_T]

lemma error_le : p.error ≤ (c.M ^ 500000)⁻¹ := by
  tropical unfold [error] [hp.large, c.cast_k, h.Mpos, h.Tpos]

end Deep

/-- We collect typical inequalities for use in tropical estimates.
Unfold M, width, error, u as needed. -/
lemma Deep.stock {p : c.Plan} (hp : p.Deep) :
    c.M ^ 1000000 * c.T ≤ log p.N ∧
    c.M ^ 1000000 * c.T ≤ log p.n ∧
    p.width ≤ exp c.T ∧ log p.n ≤ exp c.T ∧ (1:ℝ) ≤ p.J := by
  rw [← c.cast_k]
  exact ⟨hp.large, hp.ylarge, hp.max, hp.ymax, p.J_one⟩

end Plan

/-- Fee multiplier over volume. Usually R is the approximation radius. -/
def rate (c : Tempo) (b : Band) (R : ℝ := 0) : ℝ := ((1+R) / b.w) ^ c.m

lemma cost_eq (c : Tempo) (b : Band) (s : Side) (R : ℝ) :
    b.cost s c.m R = b.vol s * c.rate b R := rfl

variable {b : Band} {R : ℝ}

lemma rate_pos (c : Tempo) (hb : b.Good) (hr : 0 ≤ R) : 0 < c.rate b R :=
  pow_pos (div_pos (by positivity) hb.wp) _

lemma rate_mono (c : Tempo) (hb : b.Good) (hr : 0 ≤ R) {r : ℝ} (he : R ≤ r) :
    c.rate b R ≤ c.rate b r := by
  unfold rate
  have := hb.wp
  gcongr

private lemma base_big (hb : b.Good) (hr : 0 ≤ R) : 2 ≤ (1+R) / b.w := by
  tropical [hb.wp, hb.ws, hr]

lemma m_rate (c : Tempo) (hb : b.Good) (hr : 0 ≤ R) : c.M ≤ c.rate b R := by
  calc
    _ ≤ (2:ℝ) ^ c.m := by unfold M; exact_mod_cast (Nat.lt_two_pow_self (n := c.m)).le
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (base_big hb hr) _

namespace Big
variable (h : c.Big)
include h

lemma base_rate (hb : b.Good) (hr : 0 ≤ R) : (1+R) / b.w ≤ c.rate b R :=
  le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans (base_big hb hr))
    (Nat.cast_pos.mp h.Mpos).ne'

lemma r_rate (hb : b.Good) (hr : 0 ≤ R) : R ≤ c.rate b R := by
  tropical [h.base_rate hb hr, hr, hb.wp, hb.ws, c.rate_pos hb hr]

lemma cost_k (hb : b.Good) (s : Side) (hr : 0 ≤ R) :
    b.vol s * c.rate b R ^ 1000000 ≤ b.cost s c.k R := by
  rw [rate, ← pow_mul, Band.cost]
  apply mul_le_mul_of_nonneg_left _ (hb.vol_pos s).le
  apply pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (base_big hb hr))
  tropical unfold [k, M] [h.start]

lemma fits (hb : FitsBand c.T b) : FitsBand c.horizon b where
  toGood := hb.toGood
  time := hb.time.trans h.horizon_top
  mass := hb.mass.trans h.horizon_top
  width := (exp_le_exp.mpr (neg_le_neg h.horizon_top)).trans hb.width

omit h in
lemma w_inv (hb : exp (-c.T) ≤ b.w) : b.w⁻¹ ≤ exp c.T := by
  rw [← inv_inv (exp _), ← exp_neg]
  exact inv_anti₀ (exp_pos _) hb

lemma rate_P {b : Band} (hb : exp (-c.T) ≤ b.w) : c.rate b c.P ≤ c.q := by
  have hp := (exp_pos _).trans_le hb
  apply le_trans _ h.P_budget
  apply pow_le_pow_left₀ (div_nonneg (by linarith [h.P_one]) hp.le)
  tropical [h.P_one, w_inv hb, hp]

lemma rate_q (hb : FitsBand c.T b) (hr : 0 ≤ R) (hr' : R ≤ exp c.T) :
    c.rate b R ≤ c.q := by
  have : R ≤ c.P := hr'.trans (exp_le_exp.mpr (by linarith [h.Tpos]))
  exact (c.rate_mono hb.toGood hr this).trans (h.rate_P hb.width)

omit h in
lemma mass_bnd (hb : FitsBand c.T b) :
    (exp c.T)⁻¹ ≤ b.m ∧ b.m ≤ exp c.T := by
  rw [← exp_neg, ← exp_log hb.toGood.mp, exp_le_exp, exp_le_exp]
  exact abs_le.mp hb.mass

omit h in
lemma other_bnd (hb : FitsBand c.T b) (s : Side) :
    (exp c.T ^ 2)⁻¹ ≤ b.other s ∧ b.other s ≤ exp c.T ^ 2 := by
  have step (t : ℝ) (ht : |t| ≤ c.T) : (exp c.T)⁻¹ ≤ exp t ∧ exp t ≤ exp c.T := by
    rw [← exp_neg, exp_le_exp, exp_le_exp]
    exact abs_le.mp ht
  cases s
  · rw [Band.other]
    constructor <;> tropical [mass_bnd hb, step _ hb.time]
  · rw [Band.other]
    constructor <;> tropical [mass_bnd hb, step (-b.t) (by rw [abs_neg]; exact hb.time)]

lemma vol_bnd (hb : FitsBand c.T b) (s : Side) :
    c.q⁻¹ ≤ b.vol s ∧ b.vol s ≤ c.q := by
  have e : exp c.T ^ 3 ≤ c.q := by
    rw [← exp_nat_mul]
    push_cast
    exact h.Pq
  constructor <;> tropical unfold [Band.vol] [mass_bnd hb, other_bnd hb s, e]

/-- Slow facts for budget comparisons. -/
lemma finance (hb : b.Good) (s : Side) (hr : 0 ≤ R) :
    10 ^ 30 ≤ c.M ∧ c.M ≤ c.rate b R ∧ R ≤ c.rate b R ∧
    c.rate b 0 ≤ c.rate b R ∧ 0 < c.rate b 0 ∧ 0 < b.vol s :=
  ⟨h.start, c.m_rate hb hr, h.r_rate hb hr,
    c.rate_mono hb le_rfl hr, c.rate_pos hb le_rfl, hb.vol_pos s⟩

end Big
end Tempo
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
