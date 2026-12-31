module

public import OAI.NumberTheory.Langlands.PNT.EulerEst.HatTrace
public import OAI.NumberTheory.Langlands.PNT.Pair

/-!
Combining the local and spectral estimates for the trapezoid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.EulerEst

open Real Finset
open Complex (I)

variable {K : Type} [Field K] [NumberField K]

structure Certificate (D : EulerData K) (b R : ℕ) (C : ℝ) : Prop where
  tempered : D.Tempered
  rank : ∀ v, (D.roots v).card ≤ R
  one_le : 1 ≤ C
  formula (H : Hat) (τ : ℝ) :
    HasSum (fun z => mult D z • H.L (z + I*τ))
      (-D.trace (test H τ) + (b : ℝ) • H.L (1 + I*τ) + (b : ℝ) • H.L (I*τ))
  count (τ : ℝ) {r : ℝ} (hr : 1 ≤ r) (s : Finset ℂ) :
    ∑ z ∈ s, mult D z * Hat.kernel r (z + I*τ) ≤
      C * cost D b R (1 + log r + log (2 + |τ|))

def main (b : ℕ) (τ T : ℝ) : ℂ :=
  b * (Complex.exp ((1+I*τ)*T) / (1+I*τ))

lemma main_zero (b : ℕ) (T : ℝ) : main b 0 T = exp T • (b : ℂ) := by
  simp [main, Complex.real_smul, mul_comm]

namespace Certificate
variable {D : EulerData K} {b R : ℕ} {C : ℝ} (h : Certificate D b R C)
include h

lemma pos : 0 < C := zero_lt_one.trans_le h.one_le

lemma size_le {x : ℝ} (hx : 1 ≤ x) : sizeCost D b R ≤ C * cost D b R x :=
  le_trans (le_mul_of_one_le_left (sizeCost_pos ..).le h.one_le)
    (mul_le_mul_of_nonneg_left (cost_size _ _ _ hx) h.pos.le)

private lemma estimate (H : Hat) (τ : ℝ) {d ex em ez : ℝ} {x m : ℂ}
    (hd : 0 ≤ d)
    (hx : ‖d • smooth D H τ - x‖ ≤ ex)
    (hm : ‖d • H.L (1+I*τ) - m‖ ≤ em)
    (hz : ∀ s : Finset ℂ,
      d * ∑ z ∈ s, mult D z * ‖H.L (z + I*τ)‖ ≤ ez) :
    ‖x - b * m‖ ≤ ex + d * (D.shifts.card * (3*H.t)) + ez +
      b * (d*H.t + em) := by
  let P := H.L (1+I*τ)
  let Q := H.L (I*τ)
  let T := D.trace (test H τ)
  let Z := -T + (b : ℝ) • P + (b : ℝ) • Q
  have hz' : ‖d • Z‖ ≤ ez := by
    rw [norm_smul, Real.norm_of_nonneg hd]
    apply le_of_tendsto ((h.formula H τ).norm.const_mul d)
    filter_upwards with s
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hd).trans ?_
    simpa only [norm_smul, Real.norm_of_nonneg (mult_nonneg _ _)] using hz s
  have hQ : ‖Q‖ ≤ H.t := by simpa using H.L_le le_rfl (show (I*τ).re ≤ 0 by simp)
  have he : x - b * m =
      (x - d • smooth D H τ) + d • (smooth D H τ - T) - d • Z +
        (b : ℝ) • (d • Q + (d • P - m)) := by
    dsimp only [Z]
    simp only [Complex.real_smul, Complex.ofReal_natCast]
    ring
  rw [he]; rw [norm_sub_rev] at hx
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hx ?_)) hz')
    rw [norm_smul, Real.norm_of_nonneg hd, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (trace_le D H τ h.tempered) hd
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add ?_ hm)) (by positivity)
    rw [norm_smul, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hQ hd

lemma scales (p : Hat.Scales) (τ : ℝ)
    (hz : ∀ z, 0 < D.completed.ord z → p.Good (z + I*τ)) :
    ‖theta D τ p.S - main b τ p.S‖ ≤
      120 * p.E * (1+p.S) * (C * cost D b R (1 + p.S + log (2+|τ|))) := by
  let B := C * cost D b R (1 + p.S + log (2+|τ|))
  have S := p.S_nonneg
  have E := p.E_pos
  have hl : 0 ≤ log (2+|τ|) := log_nonneg (by linarith [abs_nonneg τ])
  have sB : sizeCost D b R ≤ B :=
    h.size_le (by linarith)
  have ht : p.hat.t ≤ p.E * (1+p.S) :=
    p.t_le.trans (le_mul_of_one_le_left (by positivity) p.one_le_E)
  refine (h.estimate p.hat τ (d := 1) zero_le_one
    (ex := 18 * B * p.E * (1+p.S)) (em := 4*p.E*(1+p.S))
    (ez := 29 * p.E * (1+p.S) * (3*B)) ?_ ?_ ?_).trans ?_
  · rw [one_smul]
    refine (smooth_le h.tempered h.rank τ p).trans ?_
    rw [mul_assoc 18 _ (R : ℝ)]
    gcongr
    exact (degree_le_sizeCost ..).trans sB
  · rw [one_smul]
    refine (p.hat.L_main (z := 1+I*τ) (by simp)).trans ?_
    rw [p.width]
    have : exp (1/2) ≤ 3 := (exp_le_exp.mpr (by norm_num)).trans exp_one_lt_three.le
    linarith [p.tail_le, p.one_le_E, mul_nonneg E.le S]
  · intro s
    rw [one_mul]
    apply p.sum_le (mult_nonneg D) (fun z h => hz z ((mult_pos D).mp h))
    intro r hr hr'
    refine (h.count τ hr s).trans ?_
    dsimp only [B]
    rw [mul_left_comm 3]
    exact mul_le_mul_of_nonneg_left (cost_le _ _ _ (by norm_num) (by
      linarith [(log_le_iff_le_exp (zero_lt_one.trans_le hr)).mpr hr', p.us])) h.pos.le
  · have tp := p.hat.t_pos
    have bn := (sizeCost_pos ..).le.trans sB
    have arch := mul_le_mul ((shifts_le_sizeCost ..).trans sB)
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3)) (by positivity) bn
    have poles := mul_le_mul ((pole_le_sizeCost ..).trans sB)
      (add_le_add ht (le_refl (4*p.E*(1+p.S)))) (by positivity) bn
    rw [one_mul, one_mul]
    change _ ≤ _ * B
    linarith only [arch, poles, show 0 ≤ p.E * (1+p.S) * B by positivity]

private lemma area (H : Hat) (hs : H.s = 1/2) (hz : OnLine D) :
    ‖(∫ u in H.s..H.t, theta D 0 u) - b * (exp H.t : ℝ)‖ ≤
      320 * exp (H.t/2) * (C * cost D b R (1 + log 2)) := by
  let B := C * cost D b R (1 + log 2)
  have sB : sizeCost D b R ≤ B :=
    h.size_le (le_add_of_nonneg_right (log_nonneg (by norm_num)))
  have tp := H.t_pos
  have d := sub_pos.mpr H.lt
  refine (h.estimate H 0 d.le (ex := 32 * B * exp (H.t/2)) (em := 9 * exp (H.t/2))
    (ez := 200 * exp (H.t/2) * B) ?_ ?_ ?_).trans ?_
  · refine (integrated_le h.tempered h.rank 0 H).trans ?_
    rw [mul_assoc 32 _ (R : ℝ)]; gcongr
    exact (degree_le_sizeCost ..).trans sB
  · rw [Complex.ofReal_zero, mul_zero, add_zero, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_exp]
    refine H.L_integrated.trans ?_
    have : exp (1/2) ≤ 3 := (exp_le_exp.mpr (by norm_num)).trans exp_one_lt_three.le
    have h₁ := mul_le_mul_of_nonneg_right this d.le
    rw [hs] at h₁ ⊢
    linarith [add_one_le_exp (H.t/2)]
  · intro s
    have hc : ∑ z ∈ s, mult D z * Hat.kernel 1 z ≤ B := by
      simpa using h.count 0 le_rfl s
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
    rw [mul_sum, mul_sum]
    apply sum_le_sum; intro z _
    rcases (mult_nonneg D z).eq_or_lt with e|e
    · simp [← e]
    rw [mul_left_comm, mul_left_comm (200 * _), Complex.ofReal_zero, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (H.line_le (hz z ((mult_pos D).mp e))) e.le
  · have bn := (sizeCost_pos ..).le.trans sB
    have qt : (H.t-H.s)*H.t ≤ 16 * exp (H.t/2) :=
      calc
        _ ≤ (4 * exp (H.t/4)) * (4 * exp (H.t/4)) := by
          gcongr <;> linarith [add_one_le_exp (H.t/4)]
        _ = _ := by rw [show H.t/2 = H.t/4 + H.t/4 by ring, exp_add]; ring
    have arch := mul_le_mul ((shifts_le_sizeCost ..).trans sB) qt (by positivity) bn
    have poles := mul_le_mul ((pole_le_sizeCost ..).trans sB)
      (add_le_add qt (le_refl (9*exp (H.t/2)))) (by positivity) bn
    change _ ≤ _ * B
    linarith only [arch, poles, show 0 ≤ B * exp (H.t/2) by positivity]

lemma integrated (hz : OnLine D) :
    ∃ B > 0, ∀ T : ℝ, 0 ≤ T →
      ‖(∫ u in (0:ℝ)..T, theta D 0 u) - b * (exp T : ℝ)‖ ≤ B * exp (T/2) := by
  have sB : sizeCost D b R ≤ C * cost D b R (1+log 2) :=
    h.size_le (le_add_of_nonneg_right (log_nonneg (by norm_num)))
  have small {T : ℝ} (h0 : 0 ≤ T) (ht : T ≤ 1/2) :
      ∫ u in (0:ℝ)..T, theta D 0 u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    rw [Set.uIcc_of_le h0]
    exact fun _ hu => (ideals K).theta_small _ (hu.2.trans ht)
  have ii (x y : ℝ) (hxy : x ≤ y) :
      IntervalIntegrable (theta D 0) MeasureTheory.volume x y :=
    (ideals K).intervalIntegrable_theta _ hxy
  have bp := (sizeCost_pos ..).trans_le sB
  refine ⟨320 * (C * cost D b R (1+log 2)), mul_pos (by norm_num) bp, fun T h0 => ?_⟩
  rcases le_or_gt T (1/2) with ht | ht
  · rw [small h0 ht, zero_sub, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, mul_comm 320, mul_assoc]
    gcongr 1
    · exact (pole_le_sizeCost ..).trans sB
    · linarith [exp_le_exp.mpr (show T ≤ 1 by linarith), exp_one_lt_three,
        add_one_le_exp (T/2)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii 0 (1/2) (by norm_num)) (ii _ T ht.le), small (by norm_num) le_rfl, zero_add,
      mul_right_comm]
    exact h.area ⟨1/2, T, le_rfl, ht⟩ rfl hz

end Certificate
end OAI.NumberTheory.Langlands.PNT.EulerEst
