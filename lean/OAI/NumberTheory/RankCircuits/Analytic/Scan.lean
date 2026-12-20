module

public import OAI.NumberTheory.RankCircuits.Analytic.ExpAvg
public import OAI.NumberTheory.RankCircuits.Analytic.Factor
public import OAI.NumberTheory.RankCircuits.Analytic.Marker

/-! Per-band calibration identities in the Gaussian certifier. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real

attribute [local cash_rule rhs] Real.exp_pos

/-- Per band per embedding data. -/
structure Scan where
  b : Band
  w : ℝ
  g : ℝ
  hg : 10 ≤ g

namespace Scan

variable (s : Scan)

def u := s.b.a⁻¹
def v := s.b.b⁻¹

lemma hu : 0 < s.u := inv_pos.mpr s.b.pos
lemma hv : 0 < s.v := inv_pos.mpr s.b.pos'
lemma huv : s.v < s.u := sub_pos.mp s.b.mu_pos

/-- Scale down by exp(−r). -/
def r := s.w - log (s.b.mu / s.u) / 2

def theta := s.b.mu / 2 + 3 * s.u * exp (-s.g)

def lhs (x : ℝ) :=
  s.r * x + s.u * gauge (2*s.g) (x/s.u) + x * exp (-s.g)

def rhs (x : ℝ) :=
  -s.r * x - s.u * gauge s.g (x/s.u) + s.u * (2*exp (-s.g))

def fee := s.b.feeG s.w + 100 / s.b.a * exp (-s.g)

open scoped NNReal

private lemma lip (c : ℝ) : LipschitzWith ‖c‖₊ (fun x ↦ c * x) :=
  lipschitzWith_smul (β := ℝ) c

lemma gauge_lhs : Config.Gauge s.lhs := by
  unfold lhs
  simp_rw [div_eq_inv_mul, mul_comm _ (exp _)]
  exact gauge_lipschitzWith (((lip s.r).add ((lip s.u).comp
    ((gauge_lipschitz (show 0 ≤ 2*s.g by cash [s.hg])).comp (lip s.u⁻¹)))).add
    (lip (exp (-s.g))))

lemma gauge_rhs : Config.Gauge s.rhs := by
  unfold rhs
  simp_rw [div_eq_inv_mul]
  exact gauge_lipschitzWith (((lip (-s.r)).sub ((lip s.u).comp
    ((gauge_lipschitz (show 0 ≤ s.g by cash [s.hg])).comp (lip s.u⁻¹)))).add
    (LipschitzWith.const _))

def rate := s.b.mu * (s.w - 1/2) + s.b.edge

lemma free_eq {x : ℝ} (hx : 0 < x) :
    s.r * (s.u * x - s.v * x) + s.u * (free x - free (s.v*x/s.u)) =
      s.rate * x + s.b.mu/2 * (x * log x) := by
  have hu := s.hu.ne'
  unfold r free
  rw [log_div s.b.mu_pos.ne' hu, log_div (mul_ne_zero s.hv.ne' hx.ne') hu,
    log_mul s.hv.ne' hx.ne']
  field_simp
  cash unfold [rate, Band.edge, Band.mu, u, v]

lemma point_bound {x : ℝ} (hx : 0 < x) :
    s.lhs (s.u*x) + s.rhs (s.v*x) ≤
      3*s.u*exp (-s.g) + (s.rate + s.u*exp (-s.g))*x +
        s.u*exp (-s.g)*x^2 + s.b.mu/2*(x*log x) := by
  unfold lhs rhs
  rw [mul_div_cancel_left₀ _ s.hu.ne']
  have hp : 0 < s.v*x/s.u := by cash [s.hu,s.hv]
  have hq : free (s.v*x/s.u) ≤ gauge s.g (s.v*x/s.u) + exp (-s.g)*(1+x^2)/2 := by
    refine (free_le_gauge (show 0 ≤ s.g by cash [s.hg]) hp).trans ?_
    have : s.v*x/s.u ≤ x := by cash [s.hu,s.huv]
    gcongr
  cash only [s.free_eq hx, hq, s.hu, gauge_le_free (show 0 ≤ 2*s.g by cash [s.hg]) hx]

lemma bound :
    s.theta + (Config.expAvg s.b.a s.lhs + Config.expAvg s.b.b s.rhs) ≤ s.fee := by
  have h := ((mean_gauge s.b.pos s.gauge_lhs).add (mean_gauge s.b.pos' s.gauge_rhs)).le
    (mean_moment _ _ _ _) (fun _ hx ↦ s.point_bound hx)
  cash [s.hu] unfold [u, rate, fee, Band.feeG, theta]

/-! ## Factorization on this band -/

def scale (z : ℂ) := (exp (-s.r) : ℂ) * z

lemma wr : s.w ≤ s.r := by
  have : s.b.mu ≤ s.u := by cash [s.hv] unfold [u, v, Band.mu]
  have h := log_nonpos (show 0 ≤ s.b.mu / s.u by cash [s.hu,s.b.mu_pos]) (by cash [s.hu])
  cash unfold [r]

lemma scale_norm (z : ℂ) : ‖s.scale z‖ = exp (-s.r) * ‖z‖ := by
  rw [scale, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]

lemma unscale (z c : ℂ) :
    z = exp s.r * (s.scale (z-c) + s.scale c) := by
  rw [scale, scale, ← mul_add, sub_add_cancel, ← mul_assoc,
    ← Complex.ofReal_mul, exp_pair, Complex.ofReal_one, one_mul]

lemma scale_small {z : ℂ} (hz : ‖z‖ ≤ 2 * exp (s.w+s.g)) :
    ‖s.scale z‖ ≤ 2 * exp s.g := by
  rw [scale_norm]
  refine (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  gcongr; cash [s.wr]

variable {t : ℝ}

def Core (t : ℝ) (z : ℂ) := core (t*s.u) s.g (s.scale z)
def Left (t : ℝ) (c : ℂ) := left (t*s.u) s.g s.r (s.scale c)
def Right (t : ℝ) (z : ℂ) := right (t*s.u) s.g s.r (s.scale z)

lemma factor_scan (z c : ℂ) (j k : ℕ) :
    (j.choose k : ℂ) * z^(j-k) =
      ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
        s.Core t (z-c) p q * s.Left t c j p * s.Right t (z-c) k q :=
  factor (s.unscale z c) j k

lemma factor_left (ht : 0 < t) {d ε : ℝ} (hε : 0 < ε) {c : ℂ}
    (hc : ‖c‖ ≤ exp (s.w + d*s.b.a - 3*s.g)) {p j : ℕ} (hp : p ≤ j) :
    ‖s.Left t c j p‖ ≤ exp (d*s.b.a*(j-p : ℝ) + t*(s.lhs (j/t) + ε)) := by
  have hv : ‖s.scale c‖ ≤ exp (d*s.b.a - 3*s.g) := by
    rw [scale_norm]
    refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    cash [s.wr]
  unfold Left
  refine (left_bound (mul_pos ht s.hu) s.hg s.r hv hp).trans ?_
  rw [exp_le_exp, lhs, div_div]
  cash unfold [G]

lemma factor_right (ht : 0 < t) {ε reach : ℝ} (hε : 0 < ε) (hr : 3*s.g ≤ reach)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * exp (s.w+s.g)) {q k : ℕ} (hq : q ≤ k) :
    ‖s.Right t z k q‖ ≤ exp (reach*(k-q : ℝ) + t*(s.rhs (k/t) + ε)) := by
  unfold Right
  refine (right_bound (mul_pos ht s.hu) s.hg s.r (s.scale_small hz) hq).trans ?_
  rw [exp_le_exp, rhs, div_div]
  cash unfold [G]

lemma exp_gap : (exp (-s.r) * exp s.w)^2 = s.b.mu / s.u := by
  have hp := div_pos s.b.mu_pos s.hu
  rw [← exp_add, pow_two, ← exp_add, show -s.r + s.w + (-s.r + s.w) =
    log (s.b.mu / s.u) by unfold r; ring, exp_log hp]

lemma rms_value :
    (exp (-s.r) * (exp s.w + exp (s.w-s.g)))^2 ≤ s.b.mu/s.u + 3 * exp (-s.g) := by
  rw [sub_eq_add_neg, exp_add, ← mul_one_add, ← mul_assoc, mul_pow, s.exp_gap]
  have h : s.b.mu/s.u ≤ 1 := by cash [s.hu,s.hv] unfold [Band.mu, u, v]
  have hg : exp (-s.g) ≤ 1 := exp_le_one_iff.mpr (by cash [s.hg])
  cash [(1+exp (-s.g))^2 - 1]

variable {L : Type} [Fintype L]

lemma sum_cost {z : L → ℂ} (hr : RMS z (exp s.w + exp (s.w-s.g))) :
    ∑ l, (‖s.scale (z l)‖^2 + exp (-s.g)) ≤
      Fintype.card L * (s.b.mu/s.u + 4 * exp (-s.g)) := by
  simp_rw [scale_norm, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  cash [hr.bound, s.rms_value]

lemma factor_core (ht : 0 < t) {z : L → ℂ} (hr : RMS z (exp s.w + exp (s.w-s.g)))
    (hz : ∀ l, ‖z l‖ ≤ 2 * exp (s.w+s.g)) (p q : L → ℕ) :
    ∏ l, ‖s.Core t (z l) (p l) (q l)‖ ≤ exp (t * (Fintype.card L * s.theta)) := by
  unfold Core
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun l _ ↦
    core_bound (mul_pos ht s.hu) s.hg (s.scale_small (hz l)) (p l) (q l))).trans ?_
  rw [← exp_sum, ← Finset.sum_div, ← Finset.mul_sum, exp_le_exp]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.sum_cost hr) (mul_pos ht s.hu).le) (by simp)).trans ?_
  cash [s.hu,t * Fintype.card L * s.b.mu] unfold [theta]

end Scan

end OAI.NumberTheory.RankCircuits.GScan
