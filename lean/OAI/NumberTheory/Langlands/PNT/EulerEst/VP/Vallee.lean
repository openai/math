module

public import OAI.NumberTheory.Langlands.PNT.Poisson
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
de la Vallée Poussin estimate. We isolate the coefficient positivity
and one possible exceptional point (related to a pole of the square).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.EulerEst.VP

open Real
open Complex (I)
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- Local-coefficient positivity; Z zeta, D character, E its square. -/
def Positive (Z D E : EulerData K) : Prop :=
  ∀ p w, ‖w‖ = 1 → 0 ≤ (3 * Z.coeff p + 4 * D.coeff p * w + E.coeff p * w^2).re

variable {Z D E : EulerData K} {b c : ℕ} {p q p' q' : ℂ}

/-- Log height, with a convenient constant. -/
private def L (t : ℝ) := 2 * log (2+|t|)

private lemma log_lower (t : ℝ) : 1/2 ≤ log (2+|t|) := by
  have h : -(1/2:ℝ) ≥ log ((2:ℝ)⁻¹) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  rw [log_inv] at h
  linarith [log_le_log (by norm_num) (show (2:ℝ) ≤ 2+|t| by simp)]

private lemma L_one (t : ℝ) : 1 ≤ L t := by unfold L; linarith [log_lower t]

private lemma reduc (hD : Pair D b p q) [Hadamard] :
    ∃ B > 0, ∀ (t : ℝ) (s : ℂ), 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 * |t| →
      ∀ f : Finset ℂ, ∑ z ∈ f, mult D z * poisson s z ≤
        (logDeriv D.L s).re + B * L t + b * poisson s p := by
  have dp : 0 < dg+1 := by linarith [dg_pos]
  have cp := cost_pos D b 0 le_rfl
  refine ⟨(dg+1)*cost D b 0 1 + b, by positivity, fun t s hs hs' hi f => ?_⟩
  have log_le : log (2+‖s‖) ≤ L t := by
    rw [L, two_mul, ← log_mul (by positivity) (by positivity)]
    have hn := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith)] at hn
    exact log_le_log (by positivity) (by nlinarith [abs_nonneg t])
  have cst : cost D b 0 (L t) ≤ L t * cost D b 0 1 :=
    cost_le _ _ _ (L_one t) (by simp)
  have w : poisson s q ≤ 1 := by
    rw [← inv_one]
    exact poisson_le zero_lt_one (le_trans
      (by rw [Complex.sub_re, hD.q_re]; linarith) (Complex.re_le_norm (s-q)))
  refine (hD.inequality hs 0 (L t) log_le f).trans ?_
  linarith [mul_le_mul_of_nonneg_left cst dp.le,
    mul_le_mul_of_nonneg_left (w.trans (L_one t)) (Nat.cast_nonneg (α := ℝ) b)]

private lemma local_nonneg (hP : Positive Z D E) (a t : ℝ) (r : FinPlace K × ℕ+) :
    0 ≤ (3 * Z.vonMangoldtTerm a r + 4 * D.vonMangoldtTerm (a + I*t) r +
      E.vonMangoldtTerm (a + 2*I*t) r).re := by
  let x := primeTimeK r
  let w := Complex.exp (-I*t*x)
  let m := r.1.logNorm * exp (-a*x)
  have hw : ‖w‖ = 1 := by simp [w, Complex.norm_exp]
  have hm : 0 ≤ m := mul_nonneg r.1.logNorm_pos.le (exp_pos _).le
  have he : 3 * Z.vonMangoldtTerm a r + 4 * D.vonMangoldtTerm (a + I*t) r +
      E.vonMangoldtTerm (a + 2*I*t) r =
      m * (3 * Z.coeff r + 4 * D.coeff r * w + E.coeff r * w^2) := by
    unfold EulerData.vonMangoldtTerm w m
    push_cast
    rw [show -(a + I*t)*x = -(a:ℂ)*x + -I*t*x by ring,
      show -(a + 2*I*t)*x = -(a:ℂ)*x + (-I*t*x + -I*t*x) by ring]
    simp only [Complex.exp_add]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hm (hP _ _ hw)

variable (hZ : Pair Z 1 1 0) (hD : Pair D b p q) (hE : Pair E c p' q')
  (hP : Positive Z D E)
include hZ hD hE hP

private lemma positive {a : ℝ} (ha : 1 < a) (t : ℝ) :
    3 * (logDeriv Z.L a).re + 4 * (logDeriv D.L (a+I*t)).re +
      (logDeriv E.L (a+2*I*t)).re ≤ 0 := by
  have hz := hZ.continuation.hasSum_neg_logDeriv_L hZ.tempered.growth (s := a) (by simpa)
  have hd := hD.continuation.hasSum_neg_logDeriv_L hD.tempered.growth (s := a+I*t) (by simpa)
  have he := hE.continuation.hasSum_neg_logDeriv_L hE.tempered.growth (s := a+2*I*t) (by simpa)
  have h := ge_of_tendsto (Complex.reCLM.hasSum (((hz.mul_left 3).add (hd.mul_left 4)).add he))
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun r _ => local_nonneg hP a t r)
  simp at h
  linarith

omit hZ hD hE hP

private lemma horiz (s z : ℂ) (hz : z.im = s.im) :
    poisson s z = (s.re-z.re)⁻¹ := by
  rw [poisson_eq, hz, sub_self]
  simp only [sq, zero_mul, add_zero]
  by_cases h : s.re-z.re = 0
  · simp [h]
  · field_simp

private lemma separation (halign : p'.im = 2*p.im)
    (h0 : b ≠ 0 ∨ c ≠ 0 → D.completed.ord p ≤ 0)
    (hD : Pair D b p q) :
    ∃ δ > 0, ∀ z, 0 < D.completed.ord z → 1-z.re ≤ δ → ∀ a : ℝ,
      b * poisson (a + I*z.im) p ≤ b * δ⁻¹ ∧
      c * poisson (a + 2*I*z.im) p' ≤ c * δ⁻¹ := by
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhdsWithin_iff.mp (D.completed.eventually_ne_zero p)
  refine ⟨r/2, by positivity, fun z hz zr a => ?_⟩
  by_cases bc : b ≠ 0 ∨ c ≠ 0
  swap
  · push Not at bc
    simp [bc]
  have hd : r ≤ ‖z-p‖ := by
    have zp : z ≠ p := fun e => (h0 bc).not_gt (e ▸ hz)
    by_contra! hlt
    exact hz.ne' ((D.completed.ord_eq_zero_iff z).mpr
      (hr ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), zp⟩))
  have him : r/2 ≤ |z.im-p.im| := by
    have hu := Complex.norm_le_abs_re_add_abs_im (z-p)
    rw [Complex.sub_re, Complex.sub_im, hD.p_re,
      abs_of_nonpos (sub_nonpos.mpr (hD.support hz.ne').2)] at hu
    linarith
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply poisson_le (by positivity)
    exact le_trans (by simpa using him) (Complex.abs_im_le_norm _)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply poisson_le (by positivity)
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [halign, ← mul_sub, abs_mul]
    linarith

variable [Hadamard] (halign : p'.im = 2*p.im)
    (h0 : c ≠ 0 → D.completed.ord p ≤ 0)
include hZ hD hE hP halign h0

private lemma combined : ∃ δ > 0, ∃ B > 0, ∀ z, 0 < D.completed.ord z →
    1-z.re ≤ δ → ∀ a : ℝ, 1 < a → a ≤ 2 →
      4 * (a-z.re)⁻¹ ≤ B * L z.im + 3 * (a-1)⁻¹ := by
  obtain ⟨δ,d,s⟩ := separation halign (fun h => h.elim
    (fun bn => by have := hD.at_p; omega) h0) hD
  obtain ⟨B,hB,zeta⟩ := reduc hZ
  obtain ⟨A,hA,tw⟩ := reduc hD
  obtain ⟨C,hC,sq'⟩ := reduc hE
  refine ⟨δ,d,3*B + 4*A + C + (4*b+c)*δ⁻¹, by positivity,
    fun z hz zr a ha ha' => ?_⟩
  have z1 := (hD.support hz.ne').2
  have hn : |z.im| ≤ 2*|z.im| := by linarith [abs_nonneg z.im]
  have hzeta := zeta z.im a ha ha' (by simp) ∅
  have htw := tw z.im (a + I*z.im) (by simpa) (by simpa) (by simpa) {z}
  have hsq := sq' z.im (a+2*I*z.im) (by simpa) (by simpa) (by simp [abs_mul]) ∅
  rw [horiz _ _ (by simp)] at hzeta
  rw [Finset.sum_singleton, horiz _ z (by simp)] at htw
  simp only [Finset.sum_empty, Complex.ofReal_re, Complex.one_re, Nat.cast_one,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_self, add_zero] at hzeta htw hsq
  have low := le_mul_of_one_le_left (inv_nonneg.mpr (show 0 ≤ a-z.re by linarith))
    (one_le_mult D hz)
  obtain ⟨s₁,s₂⟩ := s z hz zr a
  linarith only [positive hZ hD hE hP ha z.im, hzeta, htw, hsq, low, s₁, s₂,
    le_mul_of_one_le_right (show 0 ≤ (4*(b:ℝ)+c)*δ⁻¹ by positivity) (L_one z.im)]

theorem region : HasRegion D := by
  obtain ⟨δ,d,B,bp,h⟩ := combined hZ hD hE hP halign h0
  let k := min δ (min 1 ((1/2)/B))
  have kp : 0 < k := by unfold k; positivity
  have kb : B*k ≤ 1/2 := by
    rw [mul_comm, ← le_div_iff₀ bp]
    exact le_trans (min_le_right ..) (min_le_right ..)
  refine ⟨k/16, by positivity, fun z hz => ?_⟩
  let x := k / L z.im
  have lp := zero_lt_one.trans_le (L_one z.im)
  have xp := div_pos kp lp
  have xk : x ≤ k := div_le_self kp.le (L_one z.im)
  have x1 : x ≤ 1 := xk.trans ((min_le_right ..).trans (min_le_left ..))
  rw [show k/16 / log (2+|z.im|) = x/8 by unfold x L; ring]
  by_contra! g
  change 0 < x at xp
  have zp : 0 < 1+x-z.re := by linarith [(hD.support hz.ne').2]
  have ub := mul_le_mul_of_nonneg_right
    (h z hz (le_trans (by linarith) (xk.trans (min_le_left ..))) (1+x)
      (by linarith) (by linarith)) xp.le
  rw [add_mul, mul_assoc B, show L z.im * x = k by exact mul_div_cancel₀ _ lp.ne',
    add_sub_cancel_left, mul_assoc 3, inv_mul_cancel₀ xp.ne'] at ub
  have lb : 7/2 < 4 * (1+x-z.re)⁻¹ * x := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, lt_div_iff₀ zp]
    linarith
  linarith

end OAI.NumberTheory.Langlands.PNT.EulerEst.VP
