module

public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.NumberTheory.Langlands.HasBound.Bounded
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Integrating call inequalities

Comparison of integrals from pointwise inequalities up to a mean.
The mean is finitely additive, so we use antitonicity and lower sums,
obtaining the appropriate one-sided bound.
-/

public section

open MeasureTheory Set Filter

namespace OAI.NumberTheory.Langlands.Rack

variable {Ω : Type*}

private theorem halve
    (f : ℝ → ℝ) (d : ℝ → ℝ → ℝ)
    (d_add : ∀ a b c, d a b + d b c = d a c)
    (d_le : ∀ a b, 0 ≤ a → a ≤ b → d a b ≤ (b-a) * (f a - f b))
    (t : ℝ) (ht : 0 ≤ t) :
    d 0 t ≤ 0 := by
  have aux (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
      d a b ≤ (1/2)^n * ((b-a) * (f a - f b)) := by
    induction n generalizing a b with
    | zero => simpa only [pow_zero, one_mul] using d_le a b ha h
    | succ n ih =>
      have hc : a ≤ (a+b)/2 := by linarith
      rw [← d_add _ ((a+b)/2), pow_succ]
      refine (add_le_add (ih _ _ ha hc) (ih _ _ (ha.trans hc) (by linarith))).trans_eq ?_
      ring
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const ((t-0) * (f 0 - f t))
  rw [zero_mul] at hl
  exact ge_of_tendsto' hl (fun n ↦ aux n 0 t le_rfl ht)

/-- Integrate against a pointwise mean upper bound. -/
theorem integral_compare (μ : Mean Ω) (f : ℝ → ℝ) (g : Ω → ℝ → ℝ)
    (if' : IntegrableOn f (Ioi 0)) (ig : ∀ s, IntegrableOn (g s) (Ioi 0))
    (af : Antitone f) (ag : ∀ s, Antitone (g s))
    (ng : ∀ s t, 0 ≤ g s t)
    (bg : ∀ t, HasBound (fun s ↦ g s t))
    (bi : HasBound (fun s ↦ ∫ t in Ioi 0, g s t))
    (h : ∀ t, 0 ≤ t → f t ≤ μ (fun s ↦ g s t)) :
    ∫ t in Ioi 0, f t ≤ μ (fun s ↦ ∫ t in Ioi 0, g s t) := by
  have leI {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (s : Ω) :
      ∫ t in a..b, g s t ≤ ∫ t in Ioi 0, g s t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set (ig s) (Eventually.of_forall (ng s))
      (Eventually.of_forall (fun _ hx ↦ ha.trans_lt hx.1))
  have bd {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : HasBound (fun s ↦ ∫ t in a..b, g s t) :=
    (HasBound.const 0).mono bi
      (fun s ↦ intervalIntegral.integral_nonneg hab (fun _ _ ↦ ng s _))
      (leI ha hab)

  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 if' tendsto_id)
    ((eventually_ge_atTop 0).mono fun t ht ↦
      le_trans ?_ (μ.mono (bd le_rfl ht) bi (leI le_rfl ht)))
  refine sub_nonpos.mp (halve f
    (fun a b ↦ (∫ r in a..b, f r) - μ (fun s ↦ ∫ r in a..b, g s r))
    ?_ ?_ t ht)
  · intro a b c
    rw [sub_add_sub_comm, intervalIntegral.integral_add_adjacent_intervals
      af.intervalIntegrable af.intervalIntegrable, ← μ.add]
    exact congrArg (_ - ·) (μ.congr (fun s ↦ intervalIntegral.integral_add_adjacent_intervals
      (ag s).intervalIntegrable (ag s).intervalIntegrable))
  intro a b ha hab
  rw [mul_sub]
  apply sub_le_sub
  · have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ f a)
      hab af.intervalIntegrable intervalIntegrable_const (fun _ hr ↦ af hr.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using this
  refine (mul_le_mul_of_nonneg_left (h b (ha.trans hab)) (sub_nonneg.mpr hab)).trans ?_
  rw [← μ.const_mul]
  refine μ.mono ((bg b).const_mul _) (bd ha hab) (fun s ↦ ?_)
  have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ g s b)
    hab intervalIntegrable_const (ag s).intervalIntegrable (fun _ hr ↦ ag s hr.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using this

/-- If a nonnegative quantity is at most `C*τ`, bound its square over `τ`. -/
theorem sq_bound {d C τ : ℝ} (hd : 0 ≤ d) (hτ : 0 ≤ τ) (h : d ≤ C * τ) :
    d ^ 2 / τ ≤ C ^ 2 * τ := by
  rcases hτ.eq_or_lt with hτ | hτ
  · simp [← hτ]
  rw [div_le_iff₀ hτ, mul_assoc, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ hd h _

theorem sq_hasBound {τ d : Ω → ℝ} {C : ℝ} (hd : ∀ s, 0 ≤ d s)
    (bt : HasBound τ) (ht : ∀ s, 0 ≤ τ s) (h : ∀ s, d s ≤ C * τ s) :
    HasBound (fun s ↦ d s ^ 2 / τ s) :=
  (HasBound.const 0).mono (bt.const_mul (C^2))
    (fun s ↦ div_nonneg (sq_nonneg _) (ht s))
    (fun s ↦ sq_bound (hd s) (ht s) (h s))

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]

omit [MetricSpace X] [BTMetric X] in
private theorem call (u v : X) {a : ℝ} (ha : 0 ≤ a) (hu : a = 0 → u = v) :
    IntegrableOn (fun t ↦ 2 * gap u (shift v (a*t))) (Ioi 0) ∧
    (∫ t in Ioi 0, 2 * gap u (shift v (a*t))) = sqGap u v / a := by
  rcases ha.eq_or_lt with h | h
  · simp [hu h.symm, ← h]
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff (fun t ↦ gap u (shift v t)) 0 h).mpr
      (integrableOn_gap_shift ..)).const_mul _
  · rw [integral_const_mul, sqGap_div _ _ h]

theorem sqGap_compare (μ : Mean Ω)
    {x y : Ω → X} {τ : Ω → ℝ} {a C : ℝ} {u v : X}
    (bx : HasBound x) (by' : HasBound y) (bt : HasBound τ)
    (ha : 0 < a) (ht : ∀ s, 0 ≤ τ s)
    (h : ∀ s, dist (x s) (y s) ≤ C * τ s)
    (hg : ∀ t, 0 ≤ t → gap u (shift v (a*t)) ≤
      μ (fun s ↦ gap (x s) (shift (y s) (τ s * t)))) :
    sqGap u v / a ≤ μ (fun s ↦ sqGap (x s) (y s) / τ s) := by
  have cs s := call (x s) (y s) (ht s)
    (fun h0 ↦ dist_le_zero.mp (by simpa only [h0, mul_zero] using h s))
  have cu := call u v ha.le (fun h0 ↦ (ha.ne' h0).elim)
  rw [← cu.2, ← μ.congr (fun s ↦ (cs s).2)]
  refine integral_compare μ _ _ cu.1 (fun s ↦ (cs s).1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ hj ↦ mul_le_mul_of_nonneg_left
      (gap_shift_antitone _ _ (mul_le_mul_of_nonneg_left hj ha.le)) zero_le_two
  · exact fun s _ _ hj ↦ mul_le_mul_of_nonneg_left
      (gap_shift_antitone _ _ (mul_le_mul_of_nonneg_left hj (ht s))) zero_le_two
  · exact fun _ _ ↦ mul_nonneg zero_le_two (gap_nonneg ..)
  · exact fun t ↦ (bx.btGap (by'.btShift (bt.mul_const t))).const_mul _
  · rw [funext (fun s ↦ (cs s).2)]
    exact (HasBound.const 0).mono (sq_hasBound (fun _ ↦ dist_nonneg) bt ht h)
      (fun s ↦ div_nonneg (sqGap_nonneg ..) (ht s)) (fun s ↦
        div_le_div_of_nonneg_right (by rw [dist_eq_d₂]; exact sqGap_le_d₂_sq ..) (ht s))
  · intro t ht'
    rw [μ.const_mul]
    exact mul_le_mul_of_nonneg_left (hg t ht') zero_le_two

theorem dist_sq_compare (μ : Mean Ω)
    {x y : Ω → X} {τ : Ω → ℝ} {a C : ℝ} {u v : X}
    (bx : HasBound x) (by' : HasBound y) (bt : HasBound τ)
    (ha : 0 < a) (ht : ∀ s, 0 ≤ τ s)
    (h : ∀ s, dist (x s) (y s) ≤ C * τ s)
    (hg : ∀ t, 0 ≤ t → gap u (shift v (a*t)) ≤
      μ (fun s ↦ gap (x s) (shift (y s) (τ s * t))))
    (hk : ∀ t, 0 ≤ t → gap v (shift u (a*t)) ≤
      μ (fun s ↦ gap (y s) (shift (x s) (τ s * t)))) :
    dist u v ^ 2 / a ≤ μ (fun s ↦ dist (x s) (y s) ^ 2 / τ s) := by
  simp only [BTMetric.dist_sq, add_div, μ.add]
  exact add_le_add (sqGap_compare μ bx by' bt ha ht h hg)
    (sqGap_compare μ by' bx bt ha ht (fun s ↦ (dist_comm ..).trans_le (h s)) hk)

end OAI.NumberTheory.Langlands.Rack
