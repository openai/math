module

public import OAI.Probability.Langlands.DyadicConv
public import OAI.NumberTheory.Langlands.LMS.ConvMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# A dyadic convolution tail estimate

A quantitative, affine-in-moments tail bound for a dyadic convolution
power. This will yield tightness of centered tensor powers in local
metric systems via pure evaluation (dyadic KM). The mean square drift
term can be expressed using second moments at dyadic levels 0 and 1.

For threshold 2H, use the majorant x²−d(x), d(x)=2H²(1−cos(x/H)).
It is nonnegative and at most x⁴/H². For iid doubling, d expectation
at least doubles up to a small error—the sine term has good sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ConvTail

open MeasureTheory.Langlands Probability.Langlands
open _root_.MeasureTheory Real

variable {H K : ℝ}

def tail (μ : Measure ℝ) (K : ℝ) : ℝ :=
  ∫ x, max (|x| - K) 0 ^ 2 ∂μ

theorem tail_nonneg (μ : Measure ℝ) (K : ℝ) : 0 ≤ tail μ K :=
  integral_nonneg fun _ => sq_nonneg _

theorem tail_test {x : ℝ} (hk : 0 ≤ K) :
    max (|x| - K) 0 ^ 2 ≤ x ^ 2 :=
  (sq_le_sq₀ (le_max_right ..) (abs_nonneg x) |>.mpr
    (max_le (sub_le_self _ hk) (abs_nonneg x))).trans_eq (sq_abs x)

def m (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ
def q (μ : Measure ℝ) : ℝ := ∫ x, x ^ 2 ∂μ
def n (k : ℕ) : ℝ := 2 ^ k

theorem one_le_n (k : ℕ) : 1 ≤ n k := one_le_pow₀ (by norm_num)
theorem n_pos (k : ℕ) : 0 < n k := zero_lt_one.trans_le (one_le_n k)


private def d (H x : ℝ) := 2 * H ^ 2 * (1 - cos (x / H))
private def D (μ : Measure ℝ) (H : ℝ) := ∫ x, d H x ∂μ

/-! ### Scalar bounds -/

private theorem taylor (z : ℝ) : z ^ 2 - 2 * (1 - cos z) ≤ z ^ 4 := by
  rcases le_total |z| 1 with h|h
  · have a := (abs_le.mp (cos_bound h)).2
    rw [(show Even 4 from ⟨2, rfl⟩).pow_abs] at a
    have hp : 0 ≤ z ^ 4 := by positivity
    linear_combination 2 * a + (43/48) * hp
  · have h' : 1 ≤ z ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one h 2
    linear_combination z ^ 2 * h' + 2 * cos_le_one z

private theorem d_nonneg (H x : ℝ) : 0 ≤ d H x :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))

private theorem d_le (hh : 0 < H) (x : ℝ) : d H x ≤ x ^ 2 := by
  unfold d
  have h := one_sub_sq_div_two_le_cos (x := x / H)
  have e := congrArg (fun w => w ^ 2) (div_mul_cancel₀ x hh.ne')
  linear_combination 2 * H ^ 2 * h + e

private theorem d_lower (hh : 0 < H) (x : ℝ) :
    H ^ 2 * (x ^ 2 - d H x) ≤ x ^ 4 := by
  unfold d
  have e (n : ℕ) := congrArg (fun w => w ^ n) (div_mul_cancel₀ x hh.ne')
  linear_combination H ^ 4 * taylor (x / H) - H ^ 2 * e 2 + e 4

private theorem tail_bound (hh : 0 < H) (x : ℝ) :
    max (|x| - 2*H) 0 ^ 2 ≤ x ^ 2 - d H x := by
  rcases le_total |x| (2*H) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linear_combination d_le hh x
  · rw [max_eq_left (sub_nonneg.mpr h)]
    unfold d
    linear_combination sq_abs x + 4 * H * h +
      2 * H ^ 2 * (abs_le.mp (abs_cos_le_one (x / H))).1

private theorem large {x : ℝ} (h : 2*K ≤ |x|) :
    x ^ 2 ≤ 4 * max (|x| - K) 0 ^ 2 := by
  have a : |x| ≤ 2 * max (|x| - K) 0 := by
    linear_combination h + 2 * le_max_left (|x| - K) 0
  linear_combination pow_le_pow_left₀ (abs_nonneg _) a 2 - sq_abs x

private theorem sq_bound (x K : ℝ) :
    x ^ 2 ≤ 4 * max (|x| - K) 0 ^ 2 + 4*K^2 := by
  rcases le_total (2*K) |x| with h|h
  · exact (large h).trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    linear_combination pow_le_pow_left₀ (abs_nonneg _) h 2 - sq_abs x

private theorem loss_bound (hh : 0 < H) (x K : ℝ) :
    H ^ 2 * (x ^ 2 - d H x) ≤
      (4 * H ^ 2) * max (|x| - K) 0 ^ 2 + 16*K^4 := by
  rcases le_total (2*K) |x| with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    linear_combination H ^ 2 * large h + H ^ 2 * d_nonneg H x
  · refine (d_lower hh x).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    have a := pow_le_pow_left₀ (abs_nonneg _) h 4
    rw [(show Even 4 from ⟨2, rfl⟩).pow_abs] at a
    linear_combination a

/-! ### Integrated bounds -/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem int_c (H : ℝ) : Integrable (fun x => cos (x / H)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (abs_cos_le_one _))

private theorem int_s (H : ℝ) : Integrable (fun x => sin (x / H)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (abs_sin_le_one _))

private theorem int_d (H : ℝ) : Integrable (d H) μ :=
  ((integrable_const 1).sub (int_c H)).const_mul _

private theorem d_eq (H : ℝ) :
    D μ H = 2 * H ^ 2 * (1 - ∫ x, cos (x/H) ∂μ) := by
  unfold D d
  rw [integral_const_mul, integral_sub (integrable_const _) (int_c H)]
  simp

private theorem D_nonneg (μ : Measure ℝ) (H : ℝ) : 0 ≤ D μ H :=
  integral_nonneg (d_nonneg H)

private theorem cos_double (H : ℝ) :
    (∫ x, cos (x/H) ∂(μ.conv μ)) =
      (∫ x, cos (x/H) ∂μ) ^ 2 - (∫ x, sin (x/H) ∂μ) ^ 2 := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop),
    sq, sq, ← integral_prod_mul, ← integral_prod_mul,
    ← integral_sub ((int_c H).mul_prod (int_c H)) ((int_s H).mul_prod (int_s H))]
  simp only [add_div, cos_add]

private theorem D_double (H : ℝ) :
    H ^ 2 * (2 * D μ H - D (μ.conv μ) H) ≤ D μ H ^ 2 := by
  suffices H ^ 2 * (2 * D μ H - D (μ.conv μ) H) ≤ D μ H ^ 2 / 2 from
    this.trans (half_le_self (sq_nonneg _))
  rw [d_eq, d_eq, cos_double]
  linear_combination 2 * H ^ 4 * sq_nonneg (∫ x, sin (x/H) ∂μ)

variable (hi : MemLp id 2 μ)

include hi

omit [IsProbabilityMeasure μ] in
private theorem int_q : Integrable (fun x => x ^ 2) μ := hi.integrable_sq

omit [IsProbabilityMeasure μ] in
private theorem int_tail (hk : 0 ≤ K) : Integrable (fun x => max (|x|-K) 0 ^ 2) μ := by
  refine (int_q hi).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact tail_test hk

private theorem D_le (hh : 0 < H) : D μ H ≤ q μ :=
  integral_mono (int_d H) (int_q hi) (d_le hh)

private theorem tail_le (hh : 0 < H) : tail μ (2 * H) ≤ q μ - D μ H := by
  rw [q, D, ← integral_sub' (int_q hi) (int_d _)]
  exact integral_mono (int_tail hi (by positivity))
    ((int_q hi).sub (int_d _)) (tail_bound hh)

private theorem mono_tail_add {f : ℝ → ℝ} {a b : ℝ} (hk : 0 ≤ K)
    (hf : Integrable f μ) (h : ∀ x, f x ≤ a * max (|x|-K) 0 ^ 2 + b) :
    (∫ x, f x ∂μ) ≤ a * tail μ K + b := by
  calc
    _ ≤ ∫ x, a * max (|x|-K) 0 ^ 2 + b ∂μ :=
      integral_mono hf (((int_tail hi hk).const_mul a).add (integrable_const _)) h
    _ = _ := by
      rw [integral_add ((int_tail hi hk).const_mul a) (integrable_const _),
        integral_const_mul, tail]
      simp

private theorem q_le (hk : 0 ≤ K) : q μ ≤ 4 * tail μ K + 4*K^2 :=
  mono_tail_add hi hk (int_q hi) (fun x => sq_bound x K)

private theorem loss_le (hh : 0 < H) (hk : 0 ≤ K) :
    H ^ 2 * (q μ - D μ H) ≤ (4 * H ^ 2) * tail μ K + 16*K^4 := by
  rw [q, D, ← integral_sub' (int_q hi) (int_d _), ← integral_const_mul]
  exact mono_tail_add hi hk (((int_q hi).sub (int_d _)).const_mul _)
    (fun x => loss_bound hh x K)

/-! ### Iteration -/

omit hi in
theorem n_succ (k : ℕ) : n (k+1) = n k * 2 := pow_succ _ _

theorem dyadic_memLp (k : ℕ) : MemLp id 2 (dyadicConv μ k) := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [dyadicConv_succ, convOrZero_eq_conv]; exact ConvMoment.memLp ih ih

theorem q_double : q (μ.conv μ) = 2 * q μ + 2 * m μ ^ 2 := by
  unfold q m
  rw [ConvMoment.second hi hi]
  ring

private theorem m_double : m (μ.conv μ) = 2 * m μ := by
  have i := hi.integrable (by norm_num)
  rw [m, ConvMoment.first i i, m, two_mul]

private theorem m_dyadic (k : ℕ) : m (dyadicConv μ k) = n k * m μ := by
  induction k with
  | zero => simp [n]
  | succ k ih =>
    rw [dyadicConv_succ, convOrZero_eq_conv, m_double (dyadic_memLp hi k), n_succ, ih]
    ring

private theorem q_dyadic (k : ℕ) :
    q (dyadicConv μ k) ≤ n k * (q μ + n k * m μ ^ 2) := by
  induction k with
  | zero =>
    simp only [dyadicConv_zero, n, pow_zero, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  | succ k ih =>
    rw [dyadicConv_succ, convOrZero_eq_conv, q_double (dyadic_memLp hi k), n_succ, m_dyadic hi]
    linear_combination 2 * ih

private theorem D_dyadic (hh : 0 < H) {R : ℝ} (k : ℕ)
    (hr : q μ + n k * m μ ^ 2 ≤ R) :
    H ^ 2 * (n k * D μ H - D (dyadicConv μ k) H) ≤ (n k * R) ^ 2 := by
  induction k with
  | zero =>
    simp only [dyadicConv_zero, n, pow_zero, one_mul, sub_self, mul_zero]
    exact sq_nonneg _
  | succ k ih =>
    have hk := n_pos k
    rw [n_succ] at hr
    have hr' : q μ + n k * m μ ^ 2 ≤ R := by
      linear_combination hr + n k * sq_nonneg (m μ)
    have hd : D (dyadicConv μ k) H ≤ n k * R :=
      (D_le (dyadic_memLp hi k) hh).trans
        ((q_dyadic hi k).trans (mul_le_mul_of_nonneg_left hr' hk.le))
    have hs := (D_double (μ := dyadicConv μ k) H).trans
      (pow_le_pow_left₀ (D_nonneg _ _) hd 2)
    rw [dyadicConv_succ, convOrZero_eq_conv, n_succ]
    linear_combination 2 * ih hr' + hs + sq_nonneg (n k * R)

/-- Dyadic tail inequality. No compact-support assumption required. -/
theorem estimate (k : ℕ) (hh : 0 < H) (hk : 0 ≤ K) :
    H ^ 2 * tail (dyadicConv μ k) (2 * H) ≤
      H ^ 2 * n k * (8 * (tail μ K + n k * m μ ^ 2)) +
        80 * (n k)^2 * K^4 := by
  have hn := n_pos k
  have ht := tail_le (dyadic_memLp hi k) hh
  have hq := q_dyadic hi k
  have hq₀ := q_le hi hk
  have hb : 0 ≤ n k * m μ ^ 2 := by positivity
  rcases le_total (tail μ K + n k * m μ ^ 2) (K^2) with h|h
  · -- Small tails: track loss via cosine; base loss small, dyadic deficit small.
    have hr : q μ + n k * m μ ^ 2 ≤ 8 * K^2 := by
      linear_combination hq₀ + 4*h + 3*hb
    linear_combination
      H ^ 2 * ht + H ^ 2 * hq +
      D_dyadic hi hh k hr + n k * loss_le hi hh hk +
      H ^ 2 * n k * (4 * tail_nonneg μ K + 7 * hb) +
      16 * n k * K ^ 4 * one_le_n k
  · -- Trivial tail bound by second moment
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    linear_combination
      H ^ 2 * ht + H ^ 2 * hq + H ^ 2 * D_nonneg (dyadicConv μ k) H +
      H ^ 2 * n k * (hq₀ + 4*h + 3*hb)

end OAI.NumberTheory.Langlands.LMS.ConvTail
