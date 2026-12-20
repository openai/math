module

public import OAI.NumberTheory.RankCircuits.Window.Heat.Pair
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


def clipCov (θ a b : ℝ) : ℝ :=
  ∫ z, clip a z.1 * clip b z.2 ∂pair θ

lemma clip_prod_le (a b x y : ℝ) :
    |clip a x * clip b y| ≤ |a| * |b| := by
  rw [abs_mul]; gcongr 1 <;> exact clip_le_left ..

lemma clip_prod_int {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (a b : ℝ) :
    Integrable (fun z => clip a z.1 * clip b z.2) μ :=
  intable_c (by fun_prop) _ (fun _ => clip_prod_le ..)

lemma clipCov_comm (θ a b : ℝ) : clipCov θ a b = clipCov θ b a := by
  unfold clipCov
  rw [← int_map (pair_swap θ) (fun z => clip a z.1 * clip b z.2) (by fun_prop)]
  simp [mul_comm]

lemma clipCov_neg_left (θ a b : ℝ) : clipCov θ (-a) b = -clipCov θ a b := by
  simp [clipCov, clip_neg_left, integral_neg]

lemma clipCov_neg_right (θ a b : ℝ) : clipCov θ a (-b) = -clipCov θ a b := by
  simp [clipCov, clip_neg_left, integral_neg]

lemma clipCov_le (θ a b : ℝ) : |clipCov θ a b| ≤ 2 := by
  have ix : Integrable (fun z => z.1^2) (pair θ) :=
    (pair_fst θ).integrable_comp_of_integrable gauss_intable_sq
  have iy : Integrable (fun z => z.2^2) (pair θ) :=
    (pair_snd θ).integrable_comp_of_integrable gauss_intable_sq
  apply abs_int_bound (fun z => (z.1^2 + z.2^2)/2) ((ix.add iy).div_const 2)
  · intro z
    rw [abs_mul]
    apply (mul_le_mul (clip_le _ _) (clip_le _ _) (abs_nonneg _) (abs_nonneg _)).trans
    linarith only [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
  · rw [integral_div, integral_add ix iy,
      int_map (pair_fst θ) (fun x => x^2) (by fun_prop),
      int_map (pair_snd θ) (fun x => x^2) (by fun_prop), gauss_sq]
    norm_num

lemma clipCov_sub_left (θ a b c : ℝ) :
    |clipCov θ a b - clipCov θ c b| ≤ |a-c| * 2 := by
  rw [clipCov, clipCov, ← integral_sub (clip_prod_int ..) (clip_prod_int ..)]
  apply abs_int_bound (fun z => |a-c| * |z.2|) <|
    ((pair_snd θ).integrable_comp_of_integrable gauss_intable.abs).const_mul _
  · intro z
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (clip_sub_left_le ..) (clip_le ..) (abs_nonneg _) (abs_nonneg _)
  · rw [integral_const_mul, int_map (pair_snd θ) abs (by fun_prop)]
    gcongr
    exact gauss_abs

lemma clipCov_sub (θ a b c d : ℝ) :
    |clipCov θ a b - clipCov θ c d| ≤ 2 * (|a-c| + |b-d|) := by
  rw [mul_comm, add_mul]
  apply (abs_sub_le _ (clipCov θ c b) _).trans
  apply add_le_add (clipCov_sub_left ..)
  rw [clipCov_comm θ c b, clipCov_comm θ c d]
  exact clipCov_sub_left ..

@[fun_prop] lemma continuous_clipCov (θ : ℝ) :
    Continuous fun p : ℝ × ℝ => clipCov θ p.1 p.2 := by
  apply LipschitzWith.continuous (K := 4)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  norm_num
  exact (clipCov_sub ..).trans (by
    linarith only [le_max_left |x.1-y.1| |x.2-y.2|, le_max_right |x.1-y.1| |x.2-y.2|])

@[fun_prop] lemma measurable_clipCov (θ : ℝ) :
    Measurable fun p : ℝ × ℝ => clipCov θ p.1 p.2 :=
  (continuous_clipCov θ).measurable

/-- Regression of a clip against the coordinate, normalized. -/
def gain (a : ℝ) : ℝ := (∫ x, x * clip a x ∂gauss) / 2

private lemma x_clip_int (a : ℝ) : Integrable (fun x => x * clip a x) gauss := by
  apply intable_of_bound (fun x => x^2) gauss_intable_sq (by fun_prop)
  intro x
  rw [abs_mul, ← sq_abs, sq]
  gcongr 1
  exact clip_le ..

lemma gain_sub_one {a : ℝ} (ha : 0 ≤ a) :
    |gain a - 1| ≤ 64 * exp (-(a^2/16)) := by
  have h : |∫ x, x * clip a x - x^2 ∂gauss| ≤ 128 * exp (-(a^2/16)) := by
    apply gauss_product_tail (MeasurePreserving.id _) (MeasurePreserving.id _) ha
    · intro x
      apply (abs_sub _ _).trans
      rw [abs_mul, sq, abs_mul, two_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (clip_le ..) (abs_nonneg x)) le_rfl
    · intro x (hx : |x| ≤ a)
      rw [clip_of_abs_le hx, sq, sub_self]
  rw [integral_sub (x_clip_int _) gauss_intable_sq, gauss_sq, abs_le] at h
  rw [gain, abs_le]
  constructor <;> linarith

lemma clip_regression (θ a : ℝ) :
    ∫ z, z.2 * clip a z.1 ∂pair θ = 2 * cos θ * gain a := by
  rw [← int_map (pair_mp θ) (fun z => z.2 * clip a z.1) (by fun_prop)]
  have heq (z : ℝ × ℝ) :
      (pairAt θ z).2 * clip a (pairAt θ z).1 =
      cos θ * (z.1 * clip a z.1) + sin θ * (clip a z.1 * z.2) := by
    simp only [pairAt]; ring
  simp_rw [heq]
  have hi : Integrable (clip a) gauss := intable_c (by fun_prop) _ (clip_le_left a)
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun x => x * clip a x), probReal_univ, one_smul,
    integral_prod_mul (clip a) (fun x => x), gauss_mean, gain]
  · ring
  · exact ((x_clip_int a).comp_fst gauss).const_mul _
  · exact (hi.mul_prod gauss_intable).const_mul _

lemma clipCov_tail (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |clipCov θ a b - 2 * cos θ * gain b| ≤ 128 * exp (-(a^2/16)) := by
  rw [← clip_regression,
    ← int_map (pair_swap θ) (fun z => z.2 * clip b z.1) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [clipCov, ← integral_sub (clip_prod_int ..)]
  · apply gauss_product_tail (pair_fst θ) (pair_snd θ) ha
    · intro z
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, two_mul]
      gcongr 2 <;> exact clip_le ..
    · intro z hz
      rw [clip_of_abs_le hz, sub_self]
  · apply intable_of_bound (fun z => |z.1| * |b|)
      (((pair_fst θ).integrable_comp_of_integrable gauss_intable.abs).mul_const _)
      (by fun_prop)
    intro z
    rw [abs_mul]
    gcongr 1
    exact clip_le_left ..

private lemma symmetry {f g : ℝ → ℝ}
    (hf : Integrable f gauss) (hg : Integrable g gauss)
    (h : ∀ x, f x + f (-x) = g x + g (-x)) :
    ∫ x, f x ∂gauss = ∫ x, g x ∂gauss := by
  have heq : ∫ x, f x + f (-x) ∂gauss = ∫ x, g x + g (-x) ∂gauss := by simp_rw [h]
  rw [integral_add hf, integral_add hg,
    int_map gauss_neg f hf.aestronglyMeasurable,
    int_map gauss_neg g hg.aestronglyMeasurable] at heq
  · linarith
  · exact gauss_neg.integrable_comp_of_integrable hg
  · exact gauss_neg.integrable_comp_of_integrable hf

private lemma clipCov_heat_single (θ a b t : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ x, clipCov θ a (u*b + t*x) ∂gauss =
      u * ∫ z, clip a z.1 * clip b z.2 ∂heatPair θ t u := by
  let G (x : ℝ) (z : ℝ × ℝ) := clip a z.1 * clip (u*b) (z.2 + t*x)
  have hG (x : ℝ) : Integrable (G x) (pair θ) :=
    intable_c (by unfold G; fun_prop) _ (fun _ => clip_prod_le ..)
  have hG' : Integrable (Function.uncurry G) (gauss.prod (pair θ)) :=
    intable_c (by unfold Function.uncurry G; fun_prop) _ (fun _ => clip_prod_le ..)
  calc
    _ = ∫ x, ∫ z, G x z ∂pair θ ∂gauss := by
      apply symmetry (intable_c (by fun_prop) _ (fun _ => clipCov_le ..))
        hG'.integral_prod_left
      intro x
      simp only [Function.uncurry_apply_pair]
      rw [clipCov, clipCov, ← integral_add (clip_prod_int ..) (clip_prod_int ..),
        ← integral_add (hG _) (hG _)]
      congr 1
      funext z
      unfold G
      rw [← mul_add, ← mul_add, mul_neg, ← sub_eq_add_neg, clip_wave]
      rfl
    _ = _ := by
      rw [heatPair, integral_map (by fun_prop) (by fun_prop),
        ← integral_const_mul, integral_integral hG']
      congr 1
      funext p
      dsimp
      rw [mul_left_comm u, ← clip_scale hu.le, mul_div_cancel₀ _ hu.ne']

/-- Move Gaussian noise on one clip radius to noise on the other.
In doing so the radii are rescaled reciprocally. -/
lemma clipCov_heat (θ a b t : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u^2 = 1 + t^2) :
    ∫ x, clipCov θ a (u*b + t*x) ∂gauss =
      ∫ x, clipCov θ (u*a + t*x) b ∂gauss := by
  simp_rw [show ∀ c, clipCov θ c b = clipCov θ b c from (clipCov_comm θ · b)]
  rw [clipCov_heat_single _ _ _ _ hu, clipCov_heat_single _ _ _ _ hu,
    ← int_map (heatPair_swap θ hu') (fun z => clip a z.1 * clip b z.2) (by fun_prop)]
  simp [mul_comm]

end OAI.NumberTheory.RankCircuits.Window
