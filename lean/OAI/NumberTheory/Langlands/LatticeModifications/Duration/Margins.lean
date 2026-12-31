module

public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Profit

/-!
# Leaf budgets by Mills and strict-rank subadditivity

Let p be the peak, y straightened and x actual; allow the threshold
to vary by ±t/p. At duration t, assumed Gaussian displacement
between y and x has extremely small variance. We charge (twice, in
different arguments) its upper tail past t/p to the budget. Bounding
the positive-rank losses in both directions. All estimates relative
to nominal mass, uniformly over prices in the width range.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open _root_.MeasureTheory ProbabilityTheory Filter Set Real

def target (m : Micro) (s : ℝ) := m.tail * exp (-s)

lemma target_pos (m : Micro) (s : ℝ) : 0 < target m s := by
  unfold target; positivity

/-- Envelope rate at leaf; argument actual log correction. -/
def price (m : Micro) (s r : ℝ) :=
  target m s * exp r

def low (m : Micro) := -8*m.peak⁻¹
def high (m : Micro) (W t : ℝ) := 8*m.peak⁻¹ + W/t

lemma price_pos (m : Micro) (s r : ℝ) : 0 < price m s r :=
  mul_pos (target_pos ..) (exp_pos _)

def gust (σ : ℝ) := gaussianReal 0 (σ^2).toNNReal

lemma straight (m : Micro) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (gust (t*m.peak)).real (Ioi ((m.peak^2 + s)*t)) = m.leafTail s := by
  rw [m.leafTail_eq_normal, ← Normal.gaussian_Ioi, gust, Normal.gaussian_sq,
    Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have eq : (t*m.peak * ·) ⁻¹' Ioi ((m.peak^2 + s)*t) =
      Ioi ((m.peak^2+s)/m.peak) := by
    ext
    simp only [mem_preimage, mem_Ioi, div_lt_iff₀' m.peak_pos]
    rw [mul_comm _ t, mul_assoc, mul_lt_mul_iff_right₀ ht]
  rw [eq]; rfl

lemma M_two (m : Micro) : 2 ≤ m.M :=
  le_trans (by linarith [add_one_le_exp (1:ℝ)]) m.gt.le

lemma cap_cross (m : Micro) {s t σ : ℝ} (hn : 0 ≤ σ)
    (hσ : σ ≤ t / m.M^64) (hs : s ≤ m.peak) :
    (gust σ).real (Ioi (m.peak⁻¹*t)) ≤ m.peak⁻¹ * target m s := by
  have mm : 1 ≤ m.M := (by norm_num : (1:ℝ) ≤ 2).trans (M_two m)
  have p : m.peak ≤ m.M^31 := by
    rw [Micro.peak, Micro.nu, pow_succ' m.M 30]
    gcongr
    exact log_le_self m.M_pos.le
  have pp : m.peak^2 + (s+m.peak) ≤ m.M^64 := by
    have hp : m.peak^2 ≤ m.M^62 := (pow_le_pow_left₀ m.peak_pos.le p 2).trans_eq
      (pow_mul m.M 31 2).symm
    have hp' := p.trans (pow_le_pow_right₀ mm (show 31 ≤ 62 by decide))
    rw [show 64 = 62 + 2 from rfl, pow_add]
    have h := pow_le_pow_left₀ (by norm_num) (M_two m) 2
    nlinarith [pow_nonneg m.M_pos.le 62]
  apply le_trans (b := m.leafTail (s+m.peak))
  · rw [gust, Normal.gaussian_sq, m.leafTail_eq_normal, ← Normal.gaussian_Ioi,
      Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    refine measureReal_mono (μ := gaussianReal 0 1) ?_
    intro x hx
    change m.peak⁻¹*t < σ*x at hx
    change _ < x
    contrapose! hx
    refine (mul_le_mul_of_nonneg_left hx hn).trans ?_
    rw [← mul_div_assoc, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ m.peak_pos.le
    exact (mul_le_mul_of_nonneg_left pp hn).trans ((le_div_iff₀ (by positivity)).mp hσ)
  · refine (m.leafTail_le _).trans ?_
    rw [neg_add, exp_add, ← mul_assoc, exp_neg m.peak, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ m.peak_pos (by linarith [add_one_le_exp m.peak])) (by positivity)

private lemma exp_cost {δ : ℝ} (hn : 0 ≤ δ) (hs : δ ≤ 1/32) :
    exp (-8*δ) + δ ≤ exp (-δ) * (1 - δ) := by
  calc
    _ ≤ (1 - 4*δ) + δ := by
      gcongr
      rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (8*δ)) (by linarith : 0 ≤ 1-4*δ)]
    _ ≤ (1 - δ) * (1 - δ) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-δ)]) (by linarith)


structure Margin (m : Micro) (s : ℝ) : Prop where
  small : s ≤ m.peak
  tall : price m s (low m) + m.peak⁻¹ * target m s ≤ m.leafTail (s + m.peak⁻¹)

lemma peak_ge (m : Micro) : m.M ≤ m.peak :=
  le_mul_of_one_le_right m.M_pos.le (one_le_pow₀ m.lg_gt.le)

lemma margin (c : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, ∀ s : ℝ, |s| ≤ c → Margin m s := by
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (max c 32)), Micro.mills (c+1)]
    with m hm mills s hs
  have hp := (le_max_right _ _).trans (hm.trans (peak_ge m))
  refine ⟨(le_abs_self s).trans (hs.trans ((le_max_left ..).trans (hm.trans (peak_ge m)))), ?_⟩
  have hn : 0 < m.peak⁻¹ := by positivity
  have hs' : m.peak⁻¹ ≤ 1/32 := by rw [← one_div]; gcongr
  have h := neg_le_of_abs_le (mills (s + m.peak⁻¹)
    (by rw [abs_le]; constructor <;> linarith [le_abs_self s, neg_le_abs s]))
  rw [neg_add, exp_add, ← mul_assoc] at h
  unfold price low target
  linarith [mul_le_mul_of_nonneg_left (exp_cost hn.le hs')
    (show 0 ≤ m.tail * exp (-s) by positivity)]

lemma gust_cap (m : Micro) {t w W : ℝ} (ht : 0 < t) (hw : 0 < w) (hW : w ≤ W) (s : ℝ) :
    m.peak⁻¹ * target m s +
      (gust (t*m.peak)).real (Ioi ((m.peak^2+s)*t - (w + m.peak⁻¹*t))) ≤
    price m s (high m W t) := by
  let a := m.peak⁻¹ + W/t
  have ha : w + m.peak⁻¹*t ≤ a*t := by
    dsimp [a]
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
    linarith
  have hpos : 0 < W := hw.trans_le hW
  have : IsFiniteMeasure (gust (t*m.peak)) := by unfold gust; infer_instance
  calc
    _ ≤ m.peak⁻¹ * target m s + m.leafTail (s - a) := by
      rw [← straight m ht]
      exact add_le_add le_rfl (measureReal_mono (Ioi_subset_Ioi (by linarith)))
    _ ≤ target m s * (m.peak⁻¹ + exp a) := by
      rw [mul_add, mul_comm m.peak⁻¹]
      refine add_le_add le_rfl ((m.leafTail_le _).trans_eq ?_)
      rw [target, mul_assoc, ← exp_add]
      congr 2; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (target_pos ..).le
      rw [show high m W t = 7*m.peak⁻¹ + a by unfold high a; ring, exp_add _ a]
      have : 0 ≤ m.peak⁻¹ := by positivity
      have : 0 ≤ a := by unfold a; positivity
      nlinarith [add_one_le_exp (7*m.peak⁻¹), add_one_le_exp a]

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

lemma Margin.pays {m : Micro} {s : ℝ} (h : Margin m s)
    {t w W σ : ℝ} (ht : 0 < t) (hw : 0 < w) (hW : w ≤ W)
    (hn : 0 ≤ σ) (hσ : σ ≤ t / m.M^64)
    (o x y : X)
    (xy : displacement x y = gust σ)
    (yx : displacement y x = gust σ)
    (oy : displacement o y = gust (t*m.peak)) :
    let D := (m.peak^2+s)*t
    price m s (low m) ≤ (displacement o x).real (Ioi D) ∧
      (displacement y x).real (Ioi (m.peak⁻¹*t)) +
      (displacement o y).real (Ioi (D - (w + m.peak⁻¹*t))) ≤ price m s (high m W t) := by
  intro D
  have cap := cap_cross m hn hσ h.small
  constructor
  · have tri := profit_triangle (shift y (- (m.peak⁻¹*t))) (shift x 0) (shift o D)
    rw [profit_shift, profit_shift, profit_shift, xy, oy, sub_zero, zero_sub, neg_neg,
        show D - - (m.peak⁻¹*t) = (m.peak^2 + (s + m.peak⁻¹))*t by unfold D; ring,
        straight m ht] at tri
    linarith [h.tall]
  · rw [yx, oy]
    exact (add_le_add cap le_rfl).trans (gust_cap m ht hw hW s)

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
