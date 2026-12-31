module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fold
public import OAI.NumberTheory.Langlands.Charge

/-!
# Uniform clipping and Gaussian tails

Breathing room for all marker charges. Uses no joint Gaussianity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.MeasureTheory ProbabilityTheory Filter
open scoped NNReal

lemma gaussian_watt (v : ℝ≥0) : Watt (gaussianReal 0 v) (fun x => x) v := by
  have h : MemLp (fun x => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by norm_num)
  exact ⟨⟨h.integrable (by norm_num), integral_id_gaussianReal⟩,
    h.integrable_sq, by
      simpa [variance_eq_integral h.aemeasurable] using
        (variance_fun_id_gaussianReal (μ := 0) (v := v))⟩

/-- Gaussian fourth moment coefficient (exact value not needed). -/
def fourth : ℝ := ∫ x, x^4 ∂gaussianReal 0 1

lemma fourth_nonneg : 0 ≤ fourth := integral_nonneg fun x => by positivity

lemma gaussian_fourth (v : ℝ≥0) :
    Avg (gaussianReal 0 v) (fun x => x^4) (v^2 * fourth) := by
  have h : MemLp (fun x => x) ((4:ℕ):ENNReal) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' _ (by simp)
  refine ⟨?_, ?_⟩
  · simpa [(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs] using h.integrable_norm_pow'
  let c := Real.sqrt v
  have e : (gaussianReal 0 1).map (fun x => c*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; simp [c]
  rw [← e, integral_map (by fun_prop) (by fun_prop)]
  have cp : c^4 = (v:ℝ)^2 := by rw [← Real.sq_sqrt v.coe_nonneg]; ring
  simp_rw [mul_pow, cp]
  rw [integral_const_mul]
  rfl


/-- Second moment after clipping. -/
def varianceOf (f : ℝ → ℝ) (v : ℝ≥0) := ∫ x, f x ^ 2 ∂gaussianReal 0 v

lemma varianceOf_one (f) : varianceOf f 1 = m2 f := rfl

namespace Clip
variable {f : ℝ → ℝ} {R η : ℝ}

lemma watt (hf : Clip f R η) (v : ℝ≥0) :
    Watt (gaussianReal 0 v) f (varianceOf f v) := by
  let μ := gaussianReal 0 v
  have h : MemLp f 2 μ := MemLp.of_bound hf.mono.measurable.aestronglyMeasurable R
    (.of_forall fun x => by simpa using hf.le x)
  refine ⟨⟨h.integrable (by norm_num), ?_⟩, h.integrable_sq, rfl⟩
  have hp : MeasurePreserving (fun x => -x) μ μ :=
    ⟨measurable_neg, by simp [μ, gaussianReal_map_neg]⟩
  have e := hp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  simp_rw [hf.odd, integral_neg] at e
  exact neg_eq_self.mp e

lemma variance_le (hf : Clip f R η) (v : ℝ≥0) : varianceOf f v ≤ v :=
  (hf.watt v).sq.le (gaussian_watt v).sq fun x => sq_le_sq.mpr (hf.le_abs x)

lemma unit_le (hf : Clip f R η) : m2 f ≤ 1 := hf.variance_le 1

lemma weighted_abs (hR : 0 < R) (hf : Clip f R η) (hη : η ≤ R⁻¹) (x : ℝ) :
    R * |f x - x| ≤ 1 + 2*x^2 := by
  rcases le_total R |x| with h|h
  · have q : |f x - x| ≤ |x| + |x| :=
      (abs_sub _ _).trans (add_le_add (hf.le_abs x) le_rfl)
    nlinarith [mul_le_mul h q (abs_nonneg _) (abs_nonneg _), sq_abs x]
  have q := hf.approx x
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1] at q
  have v := mul_le_mul_of_nonneg_left (q.trans hη) hR.le
  rw [mul_inv_cancel₀ hR.ne'] at v
  linarith [sq_nonneg x]

private lemma mix (x y : ℝ) : (1 + 2*x^2) * |y| ≤ 2 + x^4 + 2*y^4 := by
  nlinarith [sq_abs y, sq_nonneg (x^2-|y|), sq_nonneg (1-|y|), sq_nonneg (1-y^2)]

lemma product_abs (hR : 0 < R) (hf : Clip f R η) (hη : η ≤ R⁻¹) (x y : ℝ) :
    R * |f x * f y - x*y| ≤ 4 + 3*x^4 + 3*y^4 := by
  rw [show f x * f y - x*y = (f x-x)*f y + (f y-y)*x by ring]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) hR.le) ?_
  rw [abs_mul, abs_mul, mul_add, ← mul_assoc, ← mul_assoc R _ |x|]
  calc
    _ ≤ (1 + 2*x^2) * |y| + (1 + 2*y^2) * |x| := add_le_add
      (mul_le_mul (weighted_abs hR hf hη x) (hf.le_abs y) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (weighted_abs hR hf hη y) (abs_nonneg _))
    _ ≤ _ := by linarith only [mix x y, mix y x]

end Clip

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Quantitative covariance continuity for a clipped pair.
Only marginal Gaussianity. -/
lemma covariance_bound {R η : ℝ} (hR : 0 < R) {f} (hf : Clip f R η) (hη : η ≤ R⁻¹)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ} {v w : ℝ≥0}
    (hx : MeasurePreserving x μ (gaussianReal 0 v))
    (hy : MeasurePreserving y μ (gaussianReal 0 w)) :
    R * |(∫ t, f (x t) * f (y t) ∂μ) - ∫ t, x t * y t ∂μ| ≤
      4 + 3 * (v^2 * fourth) + 3 * (w^2 * fourth) := by
  have e := (((hf.watt _).comp hx).product ((hf.watt _).comp hy)).sub
    (((gaussian_watt _).comp hx).product ((gaussian_watt _).comp hy))
  have c := ((Avg.const 4).add (((gaussian_fourth _).comp hx).mul 3)).add
    (((gaussian_fourth _).comp hy).mul 3)
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ hR.le, mul_neg, ← neg_mul]
  refine max_le ((e.mul _).le c fun t => ?_) ((e.mul _).le c fun t => ?_)
  · exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hR.le)
      (hf.product_abs hR hη ..)
  · rw [neg_mul, ← mul_neg]
    exact le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _) hR.le)
      (hf.product_abs hR hη ..)

/-- Uniform covariance closeness at sufficiently large radius. -/
theorem eventually_covariance (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
    ∀ η ≤ R⁻¹, ∀ {f}, Clip f R η →
    ∀ {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ} {v w : ℝ≥0},
    MeasurePreserving x μ (gaussianReal 0 v) →
    MeasurePreserving y μ (gaussianReal 0 w) → (v:ℝ) ≤ M → (w:ℝ) ≤ M →
    |(∫ t, f (x t) * f (y t) ∂μ) - ∫ t, x t * y t ∂μ| ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop
    ((4 + 3 * (M^2 * fourth) + 3 * (M^2 * fourth)) / ε)] with R hR h
  intro η hη f hf μ _ x y v w hx hy hv hw
  refine (mul_le_mul_iff_right₀ hR).mp ((covariance_bound hR hf hη hx hy).trans ?_)
  refine le_trans ?_ ((div_le_iff₀ hε).mp h)
  have := fourth_nonneg
  gcongr

lemma m2_nonnegative (f) : 0 ≤ m2 f := integral_nonneg fun _ => sq_nonneg _

/-- Moment convergence to 1. -/
lemma eventually_m2 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
    ∀ η ≤ R⁻¹, ∀ {f}, Clip f R η → |m2 f - 1| ≤ ε := by
  filter_upwards [eventually_covariance (Ω := ℝ) 1 hε] with R h
  intro η hη f hf
  have p := MeasurePreserving.id (gaussianReal 0 1)
  simpa only [id_eq, ← pow_two, (gaussian_watt 1).sq.eqn, NNReal.coe_one, m2] using
    h η hη hf p p (by simp) (by simp)

/-- Width seed. -/
def drop (T a x : ℝ) := max 0 (min (3*T) (a+x))

lemma drop_mono (T a) : Monotone (drop T a) :=
  fun _ _ e => max_le_max le_rfl (min_le_min le_rfl (add_le_add le_rfl e))

lemma drop_range {T} (h : 0 ≤ T) (a x) : drop T a x ∈ Set.Icc 0 (3*T) :=
  ⟨le_max_left .., max_le (by positivity) (min_le_left ..)⟩

lemma drop_le {T a x} (h : 0 < drop T a x) : drop T a x ≤ a + x := by
  unfold drop at *
  rcases lt_max_iff.mp h with h|h
  · exact h.false.elim
  exact (max_eq_right h.le).trans_le (min_le_right ..)

private lemma drop_gap {T a : ℝ} (ht : 0 ≤ T) (ha : a ∈ Set.Icc (T/2) (5*T/2)) (x) :
    T^2 * ((a+x)^2 - drop T a x ^ 2) ≤ 144 * x^4 := by
  rcases le_total (T/2) |x| with h|h
  · have hax : |a+x| ≤ 6*|x| := calc
      _ ≤ |a| + |x| := abs_add_le ..
      _ ≤ _ := by rw [abs_of_nonneg ((div_nonneg ht (by norm_num)).trans ha.1)]; linarith [ha.2]
    calc
      _ ≤ T^2 * |a+x|^2 := by
        rw [sq_abs]
        gcongr
        exact sub_le_self _ (by positivity)
      _ ≤ (2*|x|)^2 * (6*|x|)^2 := by gcongr; linarith
      _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
  · have he : drop T a x = a+x := by
      have := abs_le.mp h
      rw [drop, min_eq_right (by linarith [ha.2]), max_eq_right (by linarith [ha.1])]
    rw [he, sub_self, mul_zero]
    positivity

def dropSq (T a : ℝ) (v : ℝ≥0) :=
  ∫ x, drop T a x ^ 2 ∂gaussianReal 0 v

lemma drop_avg {T} (ht : 0 ≤ T) (a) (v) :
    Avg (gaussianReal 0 v) (fun x => drop T a x ^ 2) (dropSq T a v) := by
  have m : MemLp (drop T a) 2 (gaussianReal 0 v) :=
    MemLp.of_bound (drop_mono ..).measurable.aestronglyMeasurable (3*T)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (drop_range ht a x).1]
        exact (drop_range ht a x).2)
  exact ⟨m.integrable_sq, rfl⟩

lemma drop_sq_bound {T a : ℝ} (ht : 0 ≤ T) (ha : a ∈ Set.Icc (T/2) (5*T/2)) (v) :
    T^2 * (a^2 + v.val - dropSq T a v) ≤ 144 * (v^2 * fourth) :=
  ((((gaussian_watt v).square a).sub (drop_avg ht a v)).mul _).le
    ((gaussian_fourth v).mul 144) (drop_gap ht ha)

lemma eventually_drop (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
    ∀ a ∈ Set.Icc (T/2) (5*T/2), ∀ v : ℝ≥0, (v:ℝ) ≤ M →
      a^2 + v - dropSq T a v ≤ ε := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (144 * (M^2 * fourth) / ε)] with T ht h
  intro a ha v hv
  have t : 0 < T := zero_lt_one.trans_le ht
  refine (mul_le_mul_iff_right₀ (sq_pos_of_pos t)).mp ((drop_sq_bound t.le ha v).trans ?_)
  calc
    _ ≤ 144 * (M^2 * fourth) := by
      have := fourth_nonneg
      gcongr
    _ ≤ _ := (div_le_iff₀ he).mp (h.trans (by nlinarith))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
