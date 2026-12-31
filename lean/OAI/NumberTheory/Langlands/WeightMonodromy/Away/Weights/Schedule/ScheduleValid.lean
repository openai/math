module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Schedule

/-!
# Estimates for the band schedule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Schedule

set_option autoImplicit false

open Timing Real Filter
variable (s : Schedule)

/-- Conditions once T is large enough. -/
structure Valid (T : ℝ) : Prop where
  xlo (i) : -R T ≤ s.x T i - 2*s.L
  xhi (i) : s.x T i ≤ R T
  ylo (b) : -R T ≤ s.y T b - s.L
  yhi (b) : s.y T b ≤ R T
  low (i) : s.w T i ^ 2 * exp (s.x T i) ≤ τ T
  high (b) : s.u T ^ 2 * exp (s.y T b) ≤ τ T
  strong (i b) : s.u T ^ 3 * exp (s.y T b) ≤ τ T ^ 2 * s.w T i
  low_gap (i j) : i < j → s.x T j ≤ s.x T i - 2*s.L
  high_gap (a b) : Prod.Lex (· < ·) (· < ·) a b → s.y T b ≤ s.y T a - s.L
  /-- lower bound on crossing primes (log). -/
  early (i b) : max (T/2) ((1-s.δ)*T) ≤ s.x T i - 2*s.L - s.y T b
  /-- upper bound. -/
  late (i b) : s.x T i - (s.y T b - s.L) ≤ (1+s.δ)*T

lemma low (i) : ∀ᶠ T in atTop, s.w T i ^ 2 * exp (s.x T i) ≤ τ T :=
  (((s.w_exp i).pow 2).mul (s.x_exp i)).le τ_exp (by
    push_cast; linarith [(le_min_iff.mp (s.off_le i)).1])

lemma high (b) : ∀ᶠ T in atTop, s.u T ^ 2 * exp (s.y T b) ≤ τ T :=
  ((s.u_exp.pow 2).mul (s.y_exp b)).le τ_exp (by
    push_cast; linarith [s.off_nonneg b.1])

lemma strong (i b) : ∀ᶠ T in atTop, s.u T ^ 3 * exp (s.y T b) ≤ τ T ^ 2 * s.w T i :=
  ((s.u_exp.pow 3).mul (s.y_exp b)).le ((τ_exp.pow 2).mul (s.w_exp i)) (by
    push_cast; linarith [s.off_nonneg b.1, s.off_nonneg i])

lemma margin (T : ℝ) (h : s.L*s.d + 2*s.L ≤ s.gap*T) (tp : 0 ≤ T) :
    (∀ i j, i < j → s.x T j ≤ s.x T i - 2*s.L) ∧
    (∀ a b, Prod.Lex (· < ·) (· < ·) a b → s.y T b ≤ s.y T a - s.L) := by
  have p := s.hL
  have f (i j) (hij : i < j) : s.x T j ≤ s.x T i - (s.L*s.d + 2*s.L) := by
    unfold x
    linarith [mul_le_mul_of_nonneg_right (s.off_gap hij) tp]
  have z : 0 ≤ s.L*s.d := by positivity
  refine ⟨fun i j hij => by linarith [f i j hij],?_⟩
  intro a b hab
  cases hab with
  | left i j h =>
    simp only [y, timeAt]
    linarith [f _ _ h, show 0 ≤ s.L*j by positivity,
      mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ s.d by exact_mod_cast Nat.le_of_lt_succ i.isLt)
        (show 0 ≤ s.L by positivity)]
  | @right i j k h =>
    simp only [y,timeAt]
    linarith [
      mul_le_mul_of_nonneg_left (show (j:ℝ)+1 ≤ k by exact_mod_cast h)
        (show 0 ≤ s.L by positivity)]

lemma eventual : ∀ᶠ T in atTop, s.Valid T := by
  filter_upwards [eventually_all.mpr s.low, eventually_all.mpr s.high,
    eventually_all.mpr (fun i => eventually_all.mpr (s.strong i)),
    (tendsto_id.const_mul_atTop s.gap_pos).eventually
      (eventually_ge_atTop (s.L*s.d+2*s.L)),
    eventually_ge_atTop 0, covers 3 0] with T low high strong h tp r
  change s.L*s.d+2*s.L ≤ s.gap*T at h
  let v := min (1/100) (s.δ/4) * T
  have vg : s.gap*T ≤ v := mul_le_mul_of_nonneg_right
    (div_le_self (by have := s.hδ; positivity) (by simp)) tp
  have v₁ : v ≤ 1/100*T := mul_le_mul_of_nonneg_right (min_le_left ..) tp
  have v₂ : v ≤ s.δ/4*T := mul_le_mul_of_nonneg_right (min_le_right ..) tp
  have hx (i) : -v ≤ s.x T i ∧ s.x T i ≤ 0 :=
    ⟨neg_le_neg (mul_le_mul_of_nonneg_right (s.off_le i) tp),
      neg_nonpos.mpr (mul_nonneg (s.off_nonneg i) tp)⟩
  have p := s.hL
  have l : 2*s.L ≤ v := by linarith [show 0 ≤ s.L*s.d by positivity]
  have hy (b : s.ID) : -T-2*v ≤ s.y T b ∧ s.y T b ≤ -T+v := by
    unfold y timeAt
    have en : 0 ≤ s.L := by positivity
    constructor
    · linarith [hx b.1, mul_le_mul_of_nonneg_left
        (show (b.2:ℝ) ≤ s.d by exact_mod_cast Nat.le_of_lt_succ b.2.isLt) en]
    · linarith [hx b.1, mul_nonneg en (show 0 ≤ (b.2:ℝ) by positivity)]
  obtain ⟨mg,mg'⟩ := s.margin T h tp
  exact ⟨fun i => by linarith [hx i], fun i => by linarith [hx i],
    fun b => by linarith [hy b], fun b => by linarith [hy b],
    low, high, strong, mg, mg',
    fun i b => by rw [max_le_iff]; constructor <;> linarith [hx i,hy b],
    fun i b => by linarith [hx i,hy b]⟩

/-- Layer count for the grading comparing the bands of row i. -/
def layers (T : ℝ) (i : s.Row) := ⌈exp ((3/4+s.off i+s.gap/2)*T)⌉₊

lemma layers_pos (T : ℝ) (i : s.Row) : 0 < s.layers T i :=
  Nat.ceil_pos.mpr (exp_pos _)

lemma layers_exp (i : s.Row) :
    Exponent (fun T => (s.layers T i : ℝ)) (3/4+s.off i+s.gap/2) :=
  (affine _).ceil (by linarith [s.off_nonneg i, s.gap_pos])

/-- Layer thinness and anchor effectiveness at tolerance η > 0. -/
structure Layers (η T : ℝ) : Prop where
  thin (b : s.ID) :
    (s.layers T b.1 : ℝ)⁻¹ * degree T ≤ η * s.u T * (exp (s.y T b - s.L)*s.L)
  anchor (i : s.Row) (b : s.ID) : i < b.1 →
    s.layers T i * (R T ^ 52 * s.u T ^ 2 * exp (s.y T b)) ≤ η

lemma eventually_layers {η : ℝ} (h : 0 < η) : ∀ᶠ T in atTop, s.Layers η T := by
  have th : ∀ᶠ T in atTop, ∀ b : s.ID,
      (s.layers T b.1 : ℝ)⁻¹ * degree T ≤ η * s.u T * (exp (s.y T b - s.L)*s.L) :=
    eventually_all.mpr (fun b => ((s.layers_exp b.1).inv.mul degree_exp).le
      ((s.u_exp.cmul h).mul ((s.y_lo_exp b).mul (Rate.const tendsto_id s.hL)))
      (by linarith [s.gap_pos]))
  have an : ∀ᶠ T in atTop, ∀ (i : s.Row) (b : s.ID), i < b.1 →
      s.layers T i * (R T ^ 52 * s.u T ^ 2 * exp (s.y T b)) ≤ η := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro b
    rw [eventually_all]; intro hi
    apply ((s.layers_exp i).mul
      (((R_exp.pow 52).mul (s.u_exp.pow 2)).mul (s.y_exp b))).le (Rate.const tendsto_id h)
    push_cast
    linarith [s.off_gap hi, s.gap_pos]
  filter_upwards [th,an] with T thin anchor
  exact ⟨thin,anchor⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Schedule
