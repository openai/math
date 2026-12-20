module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import OAI.NumberTheory.RankCircuits.Window.Heat.Cov

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


variable (S : Set Nat.Primes)

def mass (d : ℝ) : ℝ := ∑ q ∈ patch S d, weight q

lemma mass_nonneg (d : ℝ) : 0 ≤ mass S d := Finset.sum_nonneg fun _ _ => (weight_pos _).le

lemma kernel_sub (f g : PPIdx → ℝ) (d : ℝ) :
    kernel S f d - kernel S g d = kernel S (fun q => f q - g q) d := by
  simp [kernel, mul_sub, Finset.sum_sub_distrib]

lemma kernel_mul (f : PPIdx → ℝ) (a d : ℝ) :
    kernel S f d * a = kernel S (fun q => f q * a) d := by
  simp [kernel, Finset.sum_mul, mul_assoc]

lemma kernel_bound {f : PPIdx → ℝ} {d B : ℝ} (h : ∀ q, |f q| ≤ B) :
    |kernel S f d| ≤ mass S d * B := by
  rw [mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_pos _).le (tent_nonneg _))]
  exact mul_le_mul (mul_le_of_le_one_right (weight_pos _).le
    ((tent_le _).trans (by linarith [width_lt_half]))) (h q) (abs_nonneg _) (weight_pos _).le

lemma tent_lip (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  have := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
  unfold tent
  rw [abs_le]
  grind [abs_nonneg]

lemma kernel_lip {f : PPIdx → ℝ} {d d' B : ℝ} (h : ∀ q, |f q| ≤ B)
    (hd : |d-d'| ≤ 1/2) :
    |kernel S f d - kernel S f d'| ≤ mass S d' * (|d-d'| * B) := by
  rw [kernel_eq_near S f hd, kernel, ← Finset.sum_sub_distrib, mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← sub_mul, ← mul_sub, mul_assoc, abs_mul, abs_of_pos (weight_pos _), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
  exact mul_le_mul ((tent_lip ..).trans (by rw [sub_sub_sub_cancel_right]))
    (h q) (abs_nonneg _) (abs_nonneg _)

lemma int_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PPIdx → ℝ} (h : ∀ q, Integrable (fun x => f x q) μ) (d : ℝ) :
    ∫ x, kernel S (f x) d ∂μ = kernel S (fun q => ∫ x, f x q ∂μ) d := by
  unfold kernel
  rw [integral_finsetSum _ (fun q _ => (h q).const_mul _)]
  simp_rw [integral_const_mul]

variable (θ : Nat.Primes → ℝ)

def mixed (d a b : ℝ) : ℝ := kernel S (fun q => clipCov (ppAngle θ q) a b) d

lemma mixed_bound (d a b : ℝ) : |mixed S θ d a b| ≤ mass S d * 2 :=
  kernel_bound S (fun _ => clipCov_le ..)

lemma K_bound (d : ℝ) : |K S θ d| ≤ mass S d * 2 := by
  apply kernel_bound
  intro q
  rw [abs_mul, abs_of_pos (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)

lemma mixed_sub (d a b c e : ℝ) :
    |mixed S θ d a b - mixed S θ d c e| ≤ mass S d * (2 * (|a-c| + |b-e|)) := by
  rw [mixed, mixed, kernel_sub]
  exact kernel_bound S (fun q => clipCov_sub ..)

lemma mixed_lip {d d' : ℝ} (hd : |d-d'| ≤ 1/2) (a b : ℝ) :
    |mixed S θ d a b - mixed S θ d' a b| ≤ mass S d' * (|d-d'| * 2) :=
  kernel_lip S (fun _ => clipCov_le ..) hd

lemma mixed_comm (d a b : ℝ) : mixed S θ d a b = mixed S θ d b a := by
  unfold mixed
  simp_rw [clipCov_comm _ a b]

lemma mixed_neg_left (d a b : ℝ) : mixed S θ d (-a) b = -mixed S θ d a b := by
  simp [mixed, kernel, clipCov_neg_left]

lemma mixed_neg_right (d a b : ℝ) : mixed S θ d a (-b) = -mixed S θ d a b := by
  simp [mixed, kernel, clipCov_neg_right]

lemma abs_mixed_abs (d a b : ℝ) :
    |mixed S θ d (abs a) (abs b)| = |mixed S θ d a b| := by
  rcases abs_cases a with h|h <;> rcases abs_cases b with k|k <;>
    simp [h.1, k.1, mixed_neg_left, mixed_neg_right]

@[fun_prop] lemma continuous_mixed :
    Continuous fun p : ℝ × ℝ × ℝ => mixed S θ p.1 p.2.1 p.2.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine ContinuousAt.congr (f := fun x : ℝ × ℝ × ℝ =>
    ∑ q ∈ patch S p.1, weight q * tent (x.1 - shift q) *
      clipCov (ppAngle θ q) x.2.1 x.2.2) ?_ ?_
  · unfold tent
    fun_prop
  · have hf : ContinuousAt Prod.fst p := by fun_prop
    filter_upwards [hf.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))]
      with x hx
    rw [Real.dist_eq] at hx
    exact (kernel_eq_near S _ hx.le).symm

@[fun_prop] lemma measurable_mixed :
    Measurable fun p : ℝ × ℝ × ℝ => mixed S θ p.1 p.2.1 p.2.2 :=
  (continuous_mixed S θ).measurable

lemma mixed_tail (d : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |mixed S θ d a b - K S θ d * gain b| ≤ mass S d * (128 * exp (-(a^2/16))) := by
  rw [mixed, K, kernel_mul, kernel_sub]
  exact kernel_bound S (fun q => clipCov_tail _ ha _)

lemma mixed_sub_K (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |mixed S θ d a b - K S θ d| ≤
      mass S d * (128 * exp (-(a^2/16))) + |K S θ d| * (64 * exp (-(b^2/16))) := by
  apply (abs_sub_le _ (K S θ d * gain b) _).trans
  apply add_le_add (mixed_tail _ _ _ ha _)
  rw [← mul_sub_one, abs_mul]
  exact mul_le_mul_of_nonneg_left (gain_sub_one hb) (abs_nonneg _)

lemma mixed_heat (d a b t : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u^2 = 1 + t^2) :
    ∫ x, mixed S θ d a (u*b + t*x) ∂gauss =
      ∫ x, mixed S θ d (u*a + t*x) b ∂gauss := by
  unfold mixed
  rw [int_kernel, int_kernel]
  · simp_rw [clipCov_heat _ _ _ _ hu hu']
  all_goals
    intro q
    exact intable_c (by fun_prop) _ (fun _ => clipCov_le ..)

/-- Common polynomial bound. -/
def MixedBound (d B : ℝ) : Prop :=
  |K S θ d| ≤ B ∧ ∀ a b, |mixed S θ d a b| ≤ B

def MixedPoly : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ d, 0 ≤ d → MixedBound S θ d (C * (1+d)^n)

lemma MixedPoly.poly_K {S θ} (h : MixedPoly S θ) : polyBound (K S θ) := by
  obtain ⟨C,n,hC,h⟩ := h
  exact ⟨C,n,hC,fun d hd => (h d hd).1⟩

lemma mixed_extrapolate {d B : ℝ} (hd : 0 ≤ d)
    (h : ∀ a ∈ Set.Icc 0 d, ∀ b ∈ Set.Icc 0 d, |mixed S θ d a b| ≤ B) :
    MixedBound S θ d (B + 512 * mass S d * exp (-(d^2/16))) := by
  have hp := mass_nonneg S d
  constructor
  · have htri (x y : ℝ) : |y| ≤ |x| + |x-y| := by
      simpa using abs_sub x (x-y)
    apply (htri (mixed S θ d d d) _).trans
    apply add_le_add (h d ⟨hd,le_rfl⟩ d ⟨hd,le_rfl⟩)
    apply (mixed_sub_K S θ d hd hd).trans
    have := mul_le_mul_of_nonneg_right (K_bound S θ d) (exp_pos (-(d^2/16))).le
    linarith [mul_nonneg hp (exp_pos (-(d^2/16))).le]
  intro a b
  rw [← abs_mixed_abs]
  have hm (x : ℝ) : min |x| d ∈ Set.Icc 0 d := ⟨le_min (abs_nonneg _) hd, min_le_right ..⟩
  have hone (x y : ℝ) :
      |mixed S θ d (abs x) y| ≤
      |mixed S θ d (min (abs x) d) y| + 256 * mass S d * exp (-(d^2/16)) := by
    rcases le_total |x| d with hx|hx
    · rw [min_eq_left hx]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right hx]
    have hx' := (mixed_tail S θ d (abs_nonneg x) y).trans
      (show _ ≤ mass S d * (128 * exp (-(d^2/16))) by gcongr)
    rw [abs_le]
    constructor <;> linarith only [
      abs_le.mp hx', abs_le.mp (mixed_tail S θ d hd y),
      abs_le.mp (le_refl |mixed S θ d d y|)]
  apply (hone a _).trans
  rw [mixed_comm]
  linarith only [hone b (min |a| d), h _ (hm b) _ (hm a)]

lemma MixedBound.mono {S θ d B B'} (h : MixedBound S θ d B) (hh : B ≤ B') :
    MixedBound S θ d B' :=
  ⟨h.1.trans hh, fun a b => (h.2 a b).trans hh⟩

lemma mixedPoly_of_eventually (hf : KernelFacts S) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (h : ∀ᶠ d in atTop, ∀ a ∈ Set.Icc 0 d, ∀ b ∈ Set.Icc 0 d,
      |mixed S θ d a b| ≤ C * (1+d)^n) : MixedPoly S θ := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  obtain ⟨M,hM,hM'⟩ := hf.patch_mass
  change ∀ d, mass S d ≤ _ at hM'
  refine ⟨C + 512*M*exp 1 + M*exp (T/2)*2, n, by positivity, fun d hd => ?_⟩
  have hp : 1 ≤ (1+d)^n := one_le_pow₀ (by linarith)
  rcases le_total T d with ht|ht
  · apply (mixed_extrapolate _ _ hd (hT d ht)).mono
    rw [add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [add_mul]
    gcongr 1
    calc
      _ ≤ 512 * (M * exp (d/2)) * exp (-(d^2/16)) := by gcongr; exact hM' _
      _ = 512 * M * exp (d/2 + -(d^2/16)) := by rw [exp_add]; ring
      _ ≤ 512 * M * exp 1 := by gcongr; linarith [sq_nonneg (d-4)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  · apply MixedBound.mono ⟨K_bound .., mixed_bound S θ d⟩
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hp)
    gcongr
    exact (hM' d).trans (by gcongr)

end OAI.NumberTheory.RankCircuits.Window
