module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ConstantTemperature

/-!
# Sweeping ruler: waves

*Arithmetic estimates* §G4. Alternative to the discrete Green kernel calculation.
We write down an approximate solution of the discrete equation
and estimate its residual (primarily the boundary layer).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open Filter Topology

def wash (R x : ℝ) : ℝ :=
  if x < -R then 0
  else if x < R then (x + R + 1) / (2 * R + 2)
  else 1

def residual (R d x : ℝ) : ℝ :=
  bar R x - (bar R (x-d) + bar R (x+d) - 2 * bar R x) / d^2

private def ratio (d : ℝ) : ℝ :=
  (Real.exp d + Real.exp (-d) - 2) / d^2

private def mix (R d x : ℝ) : ℝ :=
  bar R x - ratio d * (bar R x - wash R x)

variable {R d x : ℝ}

private theorem ratio_tendsto : Tendsto ratio (𝓝[>] 0) (𝓝 1) := by
  have e := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at e
  have z : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (Real.continuous_exp.tendsto 0)
  rw [show (1:ℝ) = 1^2 / 1 by norm_num]
  refine ((e.pow 2).div z one_ne_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [Pi.div_apply, ratio, Real.exp_neg]
  field_simp
  ring

private theorem bar_left (hx : x < -R) :
    bar R x = Real.exp (x + R) / (2 * R + 2) :=
  ite_eq_left hx

private theorem bar_right (hR : 2 < R) (hx : R < x) :
    bar R x = 1 - Real.exp (-x + R) / (2 * R + 2) := by
  rw [bar, ite_eq_right (by linarith), ite_eq_left hx]

theorem bar_mid (hl : -R ≤ x) (hr : x ≤ R) :
    bar R x = (x + R + 1) / (2 * R + 2) := by
  rw [bar, ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem tails (hR : 2 < R) (x : ℝ) :
    |bar R x - wash R x| ≤ min 1 (Real.exp (R - |x|)) ∧
    |bar R x - (if 0 ≤ x then 1 else 0)| ≤ min 1 (Real.exp (R - |x|)) := by
  have hden : 0 < 2 * R + 2 := by linarith
  have tail (y : ℝ) (hy : y ≤ 0) :
      |Real.exp y / (2 * R + 2)| ≤ min 1 (Real.exp y) := by
    rw [abs_of_nonneg (by positivity), min_eq_right (Real.exp_le_one_iff.mpr hy)]
    exact div_le_self (by positivity) (by linarith)
  by_cases hl : x < -R
  · rw [bar_left hl, wash, ite_eq_left hl, ite_eq_right (by linarith), sub_zero,
      abs_of_neg (by linarith : x < 0), show R - -x = x + R by ring]
    exact ⟨tail _ (by linarith), tail _ (by linarith)⟩
  by_cases hr : R < x
  · rw [bar_right hR hr, wash, ite_eq_right hl, ite_eq_right hr.not_gt,
      ite_eq_left (by linarith), sub_right_comm _ _ 1, sub_self, zero_sub, abs_neg,
      abs_of_pos (by linarith : 0 < x), show R - x = -x + R by ring]
    exact ⟨tail _ (by linarith), tail _ (by linarith)⟩
  rw [min_eq_left (Real.one_le_exp (sub_nonneg.mpr (abs_le.mpr ⟨not_lt.mp hl, not_lt.mp hr⟩))),
      bar_mid (not_lt.mp hl) (not_lt.mp hr), wash, ite_eq_right hl]
  have : (x + R + 1) / (2 * R + 2) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hden.le, (div_le_iff₀ hden).mpr (by linarith)⟩
  constructor <;> rw [abs_le] <;> split <;> constructor <;> linarith only [this.1,this.2]

private theorem residual_eq (hR : 2 < R) (hd : 0 < d)
    (hl : d < |x - -R|) (hr : d < |x - R|) :
    residual R d x = mix R d x := by
  unfold residual mix wash ratio
  by_cases h : x < -R
  · rw [abs_of_neg (by linarith)] at hl
    rw [ite_eq_left h, bar_left h, bar_left (by linarith), bar_left (by linarith),
      show x - d + R = x + R + -d by ring, show x + d + R = x + R + d by ring,
      Real.exp_add (x + R), Real.exp_add (x + R)]
    ring
  rw [ite_eq_right h]
  by_cases h' : x < R
  · rw [abs_of_nonneg (by linarith)] at hl
    rw [abs_of_neg (by linarith)] at hr
    rw [ite_eq_left h']
    rw [bar_mid (by linarith) (by linarith), bar_mid (by linarith) (by linarith),
      bar_mid (by linarith) (by linarith)]
    ring
  rw [abs_of_nonneg (by linarith)] at hr
  rw [ite_eq_right h', bar_right hR (by linarith), bar_right hR (by linarith),
    bar_right hR (by linarith),
    show -(x - d) + R = -x + R + d by ring, show -(x + d) + R = -x + R + -d by ring,
    Real.exp_add (-x + R), Real.exp_add (-x + R)]
  ring

private theorem affine_approx (hR : 2 < R) (hd : d ≤ 1 / 2)
    (hl : -R - 2*d ≤ x) (hr : x ≤ R + 2*d) :
    |bar R x - (x + R + 1) / (2 * R + 2)| ≤ (2*d)^2 := by
  have e (y : ℝ) (hy : - (2*d) ≤ y) (hy' : y < 0) :
      |(Real.exp y - 1 - y) / (2 * R + 2)| ≤ (2*d)^2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * R + 2)]
    refine (div_le_self (by positivity) (by linarith)).trans ?_
    exact (Real.abs_exp_sub_one_sub_id_le (by rw [abs_le]; constructor <;> linarith)).trans
      (sq_le_sq' hy (by linarith))
  by_cases h : x < -R
  · rw [bar_left h, ← sub_div,
      show Real.exp (x + R) - (x + R + 1) = Real.exp (x+R) - 1 - (x+R) by ring]
    exact e _ (by linarith) (by linarith)
  by_cases h' : R < x
  · have : bar R x - (x + R + 1) / (2 * R + 2) =
        -((Real.exp (-x + R) - 1 - (-x + R)) / (2 * R + 2)) := by
      rw [bar_right hR h']
      have : 0 < 2 * R + 2 := by linarith
      field_simp
      ring
    rw [this, abs_neg]
    exact e _ (by linarith) (by linarith)
  rw [bar_mid (not_lt.mp h) (not_lt.mp h'), sub_self, abs_zero]
  positivity

private theorem residual_le (hR : 2 < R) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hq : |ratio d| ≤ 2) (x : ℝ) :
    |residual R d x - mix R d x| ≤ 18 := by
  by_cases hx : |x| ≤ R + d
  swap
  · rw [residual_eq hR hd, sub_self, abs_zero]
    · norm_num
    all_goals
      by_contra! he
      exact hx (by rw [abs_le] at he ⊢; constructor <;> linarith)
  have a : |ratio d * (bar R x - wash R x)| ≤ 2 * 1 := by
    rw [abs_mul]
    exact mul_le_mul hq ((tails hR x).1.trans (min_le_left ..)) (abs_nonneg _) (by norm_num)
  rw [abs_le] at hx
  obtain ⟨l, r⟩ := abs_le.mp (affine_approx (x := x) hR hd' (by linarith) (by linarith))
  obtain ⟨lm, rm⟩ := abs_le.mp (affine_approx (x := x-d) hR hd' (by linarith) (by linarith))
  obtain ⟨lp, rp⟩ := abs_le.mp (affine_approx (x := x+d) hR hd' (by linarith) (by linarith))
  have b : |(bar R (x-d) + bar R (x+d) - 2 * bar R x) / d^2| ≤ 16 := by
    rw [abs_div, abs_of_pos (pow_pos hd 2), div_le_iff₀ (pow_pos hd 2), abs_le]
    constructor
    · linear_combination lm + lp + 2 * r
    · linear_combination rm + rp + 2 * l
  rw [residual, mix, abs_le]
  constructor <;> linarith only [abs_le.mp a, abs_le.mp b]

variable [Digit]

def point (k s : ℝ) (j : ℤ) : ℝ := (line j - s) / k

def wave (t : Therm) (f : ℝ → ℝ) (k s : ℝ) : Trace :=
  fun j => t.l + t.width * f (point k s j)

private def major (t : Therm) (R k : ℝ) (j : ℤ) : ℝ :=
  t.width * Real.exp (R + Real.log Digit.val / k - |line j / k|)

variable (t : Therm) {k : ℝ}

private theorem summable_major (R : ℝ) (hk : 0 < k) :
    Summable (fun j => major t R k j ^ 2) := by
  have h := div_pos log_pos hk
  have g : Summable (fun j : ℤ => Real.exp (-(2 * |line j / k|))) := by
    simp only [summable_int_iff_summable_nat_and_neg, line, Int.cast_neg, Int.cast_natCast,
      neg_mul, neg_div, abs_neg, and_self]
    refine (Real.summable_exp_nat_mul_iff.mpr (by linarith :
      -(2 * (Real.log Digit.val / k)) < 0)).congr ?_
    intro n
    rw [mul_div_assoc, abs_of_nonneg (mul_nonneg (by positivity) h.le)]
    congr 1
    ring
  refine ((g.mul_left (Real.exp (2 * (R + Real.log Digit.val / k)))).mul_left
    (t.width ^ 2)).congr ?_
  intro j
  rw [major, mul_pow, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem notch_gap (s : ℝ) :
    line (notch s) - s ∈ Set.Icc 0 (Real.log Digit.val) := by
  have h := Int.ceil_lt_add_one (s / Real.log Digit.val)
  change (notch s : ℝ) < _ at h
  have z := (lt_div_iff₀ log_pos).mp (sub_lt_iff_lt_add.mpr h)
  exact ⟨sub_nonneg.mpr (notch_le.mp le_rfl), by unfold line; linarith⟩

private theorem close_to (hR : 2 < R) (hk : 0 < k) (s : ℝ) (j : ℤ) :
    |traceAt t R k s j - wave t (wash R) k s j| ≤ major t R k (j - notch s) ∧
    |traceAt t R k s j - switch t s j| ≤ major t R k (j - notch s) := by
  let x := point k s j
  obtain ⟨n0,n1⟩ := notch_gap s
  have gap : |line (j - notch s) / k| ≤ |x| + Real.log Digit.val / k := by
    rw [show line (j - notch s) / k = x - (line (notch s) - s) / k by
      unfold x point line; rw [Int.cast_sub]; ring]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (div_nonneg n0 hk.le)]
    gcongr
  have next (a : ℝ) (ha : |bar R x - a| ≤ Real.exp (R - |x|)) :
      |traceAt t R k s j - (t.l + t.width * a)| ≤ major t R k (j - notch s) := by
    rw [traceAt, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg t.width_nonneg]
    exact mul_le_mul_of_nonneg_left
      (ha.trans (Real.exp_le_exp.mpr (by linarith only [gap]))) t.width_nonneg
  refine ⟨next _ ((tails hR x).1.trans (min_le_right ..)), ?_⟩
  rw [show switch t s j = t.l + t.width * (if 0 ≤ x then 1 else 0) by
    simp only [switch, Therm.width, x, point, le_div_iff₀ hk, zero_mul, sub_nonneg]
    split <;> ring]
  exact next _ ((tails hR x).2.trans (min_le_right ..))

private theorem shifted_major (R : ℝ) (hk : 0 < k) (s : ℝ) :
    HasSum (fun j => major t R k (j - notch s) ^ 2) (∑' j, major t R k j ^ 2) :=
  ((Equiv.subRight (notch s)).hasSum_iff (f := fun j => major t R k j ^ 2)).mpr
    (summable_major t R hk).hasSum

theorem trace_l2 (hR : 2 < R) (hk : 0 < k) (s : ℝ) :
    squareSum t (traceAt t R k s) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((((shifted_major t R hk s).summable).add (squareSum_switch t s)).mul_left 2)
  intro j
  have h := (close_to t hR hk s j).2
  linear_combination 2 * (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)
    + sq_nonneg ((traceAt t R k s j - switch t s j) - (switch t s j - switch t 0 j))

open AmbientSpace

variable [AmbientFacts] (A : Arena) [A.FlagInterpolation] [A.Fold]

private def band (n : ℕ) := Finset.Ico (- (n:ℤ)) (n:ℤ)

private theorem daub_sq (f g : Trace) (n : ℕ) :
    dist (daub A t f n) (daub A t g n) ^ 2 = weight * ∑ j ∈ band n, (f j - g j)^2 := by
  rw [daub, daub, (isometry_embed _).dist_eq, hue_sq]
  rfl

theorem trace_daubs (hR : 2 < R) (hk : 0 < k) :
    ∃ C : ℝ, ∀ s : ℝ, ∀ n : ℕ,
      dist (daub A t (traceAt t R k s) n) (daub A t (wave t (wash R) k s) n) ≤ C := by
  use Real.sqrt (weight * ∑' j, major t R k j ^ 2)
  intro s n
  apply Real.le_sqrt_of_sq_le
  rw [daub_sq, ← (shifted_major t R hk s).tsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ weight_pos.le
  refine le_trans ?_ ((shifted_major t R hk s).summable.sum_le_tsum (band n)
    (fun _ _ => sq_nonneg _))
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨l, r⟩ := abs_le.mp (close_to t hR hk s j).1
  exact sq_le_sq' l r

private theorem dist_mix (R d k s : ℝ) (n : ℕ) :
    dist (daub A t (wave t (mix R d) k s) n) (daub A t (wave t (wash R) k s) n) =
    |1-ratio d| * dist (daub A t (traceAt t R k s) n)
      (daub A t (wave t (wash R) k s) n) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, daub_sq, daub_sq, sq_abs, mul_left_comm _ weight]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_pow]
  congr 1
  simp only [wave, mix, traceAt, point]
  ring

private def layer (n : ℕ) (k s x d : ℝ) :=
  (band n).filter fun j => |point k s j - x| ≤ d

omit [AmbientFacts] in
private theorem layer_card (n : ℕ) (hk : 0 < k) (hd : 2*d < Real.log Digit.val/k)
    (s x : ℝ) : (layer n k s x d).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  have hi := abs_le.mp (Finset.mem_filter.mp hi).2
  have hj := abs_le.mp (Finset.mem_filter.mp hj).2
  have : |point k s i - point k s j| < Real.log Digit.val/k := by
    rw [abs_lt]; constructor <;> linarith
  simp only [point, ← sub_div, sub_sub_sub_cancel_right, line, ← sub_mul, mul_div_assoc,
    abs_mul] at this
  have hp := div_pos log_pos hk
  rw [abs_of_pos hp] at this
  have t : |(i:ℝ) - j| < 1 := (mul_lt_mul_iff_left₀ hp).mp (by rwa [one_mul])
  have : |i - j| < 1 := by exact_mod_cast t
  rw [abs_lt] at this
  omega

def layerBond : ℝ :=
  Real.sqrt (weight * (2 * (t.width * 18)^2))

private theorem layer_dist (hR : 2 < R) (hk : 0 < k) (hd : 0 < d)
    (hd' : d ≤ 1/2) (hqd : |ratio d| ≤ 2) (thin : 2*d < Real.log Digit.val/k)
    (s : ℝ) (n : ℕ) :
    dist (daub A t (wave t (residual R d) k s) n)
      (daub A t (wave t (mix R d) k s) n) ≤ layerBond t := by
  apply Real.le_sqrt_of_sq_le
  rw [daub_sq]
  refine mul_le_mul_of_nonneg_left ?_ weight_pos.le
  let S := layer n k s (-R) d ∪ layer n k s R d
  have sub : S ⊆ band n := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have size : S.card ≤ 2 :=
    (Finset.card_union_le ..).trans
      (add_le_add (layer_card _ hk thin ..) (layer_card _ hk thin ..))
  rw [← Finset.sum_subset sub]
  · refine (Finset.sum_le_card_nsmul _ _ ((t.width * 18)^2) ?_).trans ?_
    swap
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (sq_nonneg _)
    intro i _
    rw [wave, wave, add_sub_add_left_eq_sub, ← mul_sub, mul_pow, mul_pow]
    obtain ⟨l,r⟩ := abs_le.mp (residual_le hR hd hd' hqd (point k s i))
    exact mul_le_mul_of_nonneg_left (sq_le_sq' l r) (sq_nonneg _)
  · intro i hi outside
    simp [S, layer, hi] at outside
    rw [wave, wave, residual_eq hR hd (by rw [sub_neg_eq_add]; exact outside.1) outside.2, sub_self]
    norm_num

theorem residual_daubs (hR : 2 < R) (hk : 0 < k) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ s : ℝ, ∀ n : ℕ,
      dist (daub A t (wave t (residual R d) k s) n)
        (daub A t (wave t (wash R) k s) n) ≤ layerBond t + 1 := by
  obtain ⟨C,hC⟩ := trace_daubs t A hR hk
  have mv : Tendsto (fun d => |1-ratio d| * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ratio_tendsto).abs.mul_const C
  have thin : Tendsto (fun d => 2*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul 2
  filter_upwards [mv.eventually (ge_mem_nhds one_pos),
    ratio_tendsto.abs.eventually (ge_mem_nhds (by norm_num : |(1:ℝ)| < 2)),
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    thin.eventually (gt_mem_nhds (div_pos log_pos hk))] with d md qd hd td s n
  refine (dist_triangle ..).trans
    (add_le_add (layer_dist t A hR hk hd.1 hd.2 qd td s n) ?_)
  rw [dist_mix]
  exact (mul_le_mul_of_nonneg_left (hC s n) (abs_nonneg _)).trans md

omit [AmbientFacts] in
/-- Residual forces the exact wave recurrence, coordinatewise. -/
theorem residual_recurrence (R : ℝ) {h : ℝ} (hh : 0 < h) (hk : 0 < k) (s : ℝ) (j : ℤ) :
    (2 + (h/k)^2) * traceAt t R k s j =
      traceAt t R k (s+h) j + traceAt t R k (s-h) j +
      (h/k)^2 * wave t (residual R (h/k)) k s j := by
  let d := h/k
  let x := point k s j
  unfold traceAt
  rw [show (line j - (s + h))/k = x-d by unfold x d point; ring,
      show (line j - (s - h))/k = x+d by unfold x d point; ring]
  change (2 + d^2) * (t.l + t.width * bar R x) = (_ + _) +
    d^2 * (t.l + t.width * residual R d x)
  have : 0 < d := div_pos hh hk
  rw [residual]
  field_simp
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale
