module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BinaryCoincidence
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.InnerEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DirichletProblem
import all OAI.NumberTheory.Transcendence.Schanuel.Signs.Potential
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

-- To reuse the fence log-step estimates (including private helpers).


noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel
open scoped Topology ComplexConjugate

namespace Crossing

open CoincidenceDiskLaws Real

variable {R : ℝ} {q : ℕ} {t : ℝ} {i j : ℤ}

public lemma row : j ∈ rows q ↔ 2 * |j| ≤ q := by
  rw [rows, Finset.mem_Icc]
  rw [abs_eq_max_neg]; omega

lemma row_size : q ≤ (rows q).card := by
  rw [rows, Int.card_Icc]
  omega

lemma inhabited_rows : (rows q).Nonempty := ⟨0, row.mpr (by simp)⟩

public lemma count_pos : (0:ℝ) < (rows q).card := by
  exact_mod_cast Finset.card_pos.mpr (inhabited_rows (q := q))

lemma spacing :
    dist (pt q i) (pt q j) = |((i-j:ℤ):ℝ)| / q := by
  simp [dist_eq_norm, pt, ← mul_sub, ← sub_div, ← Int.cast_sub]

open Signs.Fence in
public lemma rest_spacing (hq : 0 < q) (hj : j ∈ rows q) :
    -4 ≤ (∑ i ∈ (rows q).erase j, log (|((i-j:ℤ):ℝ)| / (2*q))) / (rows q).card := by
  let b : ℤ := ↑(q/2)
  obtain ⟨lo, hi⟩ : -b ≤ j ∧ j ≤ b := Finset.mem_Icc.mp hj
  let r : ℝ := 2*q
  have rp : 0 < r := by unfold r; positivity
  let F (i : ℤ) := if i ≤ j then g r (j-i) else -g r (i-j-1)
  have center : F j - F (j+1) = 0 := by simp [F, g]
  rw [le_div_iff₀ count_pos]
  refine le_trans ?_ (Finset.sum_le_sum (f := fun i => F i - F (i+1)) ?_)
  · rw [Finset.sum_erase_eq_sub (h := hj), center, sub_zero,
      rows, Finset.sum_Icc_eq_sum_Ico_add _ (by omega), Finset.sum_Ico_int_sub]
    rw [sub_add_sub_cancel]
    change -4 * ((rows q).card:ℝ) ≤ F (-b) - F (b+1)
    dsimp only [F]
    rw [ite_eq_left lo, ite_eq_right (by omega), Int.cast_add, Int.cast_one,
      show (b:ℝ) + 1 - j - 1 = b - j by ring]
    have qq : (q:ℝ) ≤ (rows q).card := by exact_mod_cast row_size
    linarith only [qq, show r = 2*q from rfl,
      g_min rp (sub_nonneg.mpr (Int.cast_le.mpr lo)),
      g_min rp (sub_nonneg.mpr (Int.cast_le.mpr hi))]
  intro i ii
  dsimp only [F]
  rw [Int.cast_sub]
  rcases (Finset.mem_erase.mp ii).1.lt_or_gt with h | h
  · rw [ite_eq_left h.le, ite_eq_left (by omega), Int.cast_add, Int.cast_one, ← sub_sub,
      abs_of_neg (sub_neg.mpr (Int.cast_lt.mpr h)), neg_sub]
    exact g_step rp (by exact_mod_cast (show 1 ≤ j-i by omega))
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_sub_neg,
      Int.cast_add, Int.cast_one, show (i:ℝ) + 1 - j - 1 = i - j by ring,
      abs_of_pos (sub_pos.mpr (Int.cast_lt.mpr h))]
    exact g_step rp (by exact_mod_cast (show 1 ≤ i-j by omega))

lemma re_pt : (pt q j).re = 1/2 := by simp [pt]

lemma pt_low : 1/2 ≤ ‖pt q j‖ := re_pt.symm.trans_le (Complex.re_le_norm _)

lemma pt_bound (hj : j ∈ rows q) : ‖pt q j‖ ≤ 1 := by
  unfold pt
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_div, Complex.norm_I, one_mul,
    Complex.norm_intCast, Complex.norm_natCast, Complex.norm_ofNat, norm_one]
  have : |(j:ℝ)| / q ≤ 1 / 2 := by
    rcases q.eq_zero_or_pos with e | h
    · simp [e]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm, one_mul]
    exact_mod_cast row.mp hj
  linarith only [this]

lemma rad_pos : 0 < radius t := half_pos (exp_pos _)

section holes
variable (hq : 0 < q) (ht : log (4*q) ≤ t)
include hq ht

lemma depth_large : log 2 ≤ t :=
  (log_le_log (by norm_num) (by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith)).trans ht

lemma rad_small : radius t < 1/2 :=
  (div_lt_div_iff_of_pos_right (by norm_num)).mpr (by
    rw [exp_lt_one_iff, neg_lt_zero]
    exact (log_pos (by norm_num)).trans_le (depth_large hq ht))

lemma separation (h : i ≠ j) : 2 * radius t < dist (pt q i) (pt q j) := by
  have lo : (1:ℝ) ≤ |((i-j:ℤ):ℝ)| := by
    norm_cast
    exact Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr h))
  rw [spacing, radius, mul_div_cancel₀ _ (by norm_num)]
  have qp : (0:ℝ) < q := by positivity
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right lo qp.le)
  rw [exp_neg, one_div]
  exact (inv_lt_inv₀ (exp_pos _) qp).mpr ((show (q:ℝ) < 4*q by linarith only [qp]).trans_le
    ((log_le_iff_le_exp (by positivity)).mp ht))

variable {z : ℂ}

public lemma gap (hz : dist z (pt q j) = radius t) (h : i ≠ j) :
    dist z (pt q j) < dist z (pt q i) ∧
    log (|((i-j:ℤ):ℝ)| / (2*q)) ≤ log (dist z (pt q i)) := by
  have d := separation hq ht h
  have low : dist (pt q i) (pt q j) ≤ dist z (pt q i) + radius t := by
    rw [← hz, dist_comm z (pt q i)]
    exact dist_triangle ..
  refine ⟨by linarith only [d, hz, low], ?_⟩
  rw [mul_comm 2, ← div_div, ← spacing]
  exact log_le_log (half_pos ((mul_pos (by norm_num) rad_pos).trans d)) (by linarith only [d, low])

lemma rest (hj : j ∈ rows q) (hz : dist z (pt q j) = radius t) :
    -4 ≤ (∑ i ∈ (rows q).erase j, log (dist z (pt q i))) / (rows q).card :=
  (rest_spacing hq hj).trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ hi =>
    (gap hq ht hz (Finset.mem_erase.mp hi).1).2) count_pos.le)

lemma single :
    -2 * (t / q) ≤ log (radius t) / (rows q).card := by
  rw [radius, log_div (exp_pos _).ne' (by norm_num), log_exp]
  have tp : 0 ≤ t := (log_pos (by norm_num)).le.trans (depth_large hq ht)
  calc
    _ ≤ -2 * (t / (rows q).card) := mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left tp (by positivity) (by exact_mod_cast row_size)) (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      gcongr
      linarith only [depth_large hq ht]

lemma floor (tj : t ≤ q) (hj : j ∈ rows q) (hz : dist z (pt q j) = radius t) :
    -6 ≤ potential q z := by
  have td := div_le_one_of_le₀ tj (by positivity)
  rw [potential, Finset.expect_eq_sum_div_card, ← Finset.sum_erase_add _ _ hj, hz, add_div]
  linarith only [single hq ht, td, rest hq ht hj hz]

end holes

lemma head : |potential q 0| ≤ 6 := by
  simp only [potential, dist_zero_left]
  rw [abs_le]
  constructor
  · refine Finset.le_expect inhabited_rows fun _ _ =>
      le_trans ?_ (log_le_log (by norm_num) pt_low)
    rw [one_div, log_inv]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · exact Finset.expect_le inhabited_rows fun _ hi =>
      (log_nonpos (norm_nonneg _) (pt_bound hi)).trans (by norm_num)

lemma outer {z : ℂ} (hz : 1 < ‖z‖) : log (‖z‖ - 1) ≤ potential q z :=
  Finset.le_expect inhabited_rows fun _ hi => log_le_log (sub_pos.mpr hz)
    ((sub_le_sub_left (pt_bound hi) _).trans (by rw [dist_eq_norm]; exact norm_sub_norm_le ..))

/-! ## Domain and harmonic measure -/

def centers (q : ℕ) := pt q '' (rows q)

lemma finite_centers : (centers q).Finite := (Finset.finite_toSet _).image _

lemma as_holes : domain R q t = holes (ball 0 R) (centers q) (radius t) := by
  simp [domain, holes, centers]

lemma bay : ExteriorBallDomain (domain R q t) := by
  rw [as_holes]
  exact holes_bay (convBay isOpen_ball isBounded_ball (convex_ball ..))
    finite_centers.isClosed rad_pos

lemma harm :
    OAI.Analysis.Harmonic.Subharmonic (potential q) (closure (domain R q t)) ∧
    OAI.Analysis.Harmonic.Subharmonic (-potential q) (closure (domain R q t)) := by
  rw [as_holes]
  let s := holes (ball 0 R) (centers q) (radius t)
  let f j z := log (dist z (pt q j))
  have h j (hj : j ∈ rows q) z (hz : z ∈ closure s) :
      InnerProductSpace.HarmonicAt (f j) z := by
    simp only [f, dist_eq_norm]
    exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.mpr (dist_pos.mp (rad_pos.trans_le
        (holes_gap hz (mem_image_of_mem _ hj)))))
  have eq : potential q = (fun z => ((rows q).card:ℝ)⁻¹ * ∑ j ∈ rows q, f j z) := by
    ext; rw [potential, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [eq]
  refine ⟨(OAI.Analysis.Harmonic.Subharmonic.sum (fun j hj => OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd (h j hj))).nonneg_mul (by positivity), ?_⟩
  rw [Pi.neg_def]
  simp only [← mul_neg, ← Finset.sum_neg_distrib]
  exact (OAI.Analysis.Harmonic.Subharmonic.sum (fun j hj => OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd (fun z hz => (h j hj z hz).neg))).nonneg_mul
    (by positivity)

lemma events {h : ℂ → ℂ} (c : Continuous fun ζ : Circle => h ζ) :
    MeasurableSet (good q t h) ∧ MeasurableSet (strict q t h) := by
  simp only [good, strict, ofPred_exists, ofPred_and]
  constructor <;>
    refine MeasurableSet.iUnion (fun _ => (MeasurableSet.const _).inter ?_)
  · exact measurableSet_le (c.dist continuous_const).measurable measurable_const
  · exact measurableSet_lt (c.dist continuous_const).measurable measurable_const

section
variable [Archipelago]

lemma shore (hR : 2 ≤ R) (hq : 0 < q) (ht : log (4*q) ≤ t) :
    GeometricPeriods R q t := by
  have sm := rad_small hq ht
  have Rp : 0 < R := by linarith
  have ins : ∀ j ∈ rows q, closedBall (pt q j) (radius t) ⊆ ball 0 R := by
    intro j hj x hx
    refine (dist_triangle x (pt q j) 0).trans_lt ?_
    rw [dist_zero_right]
    exact (add_lt_add_of_lt_of_le ((mem_closedBall.mp hx).trans_lt sm)
      (pt_bound hj)).trans_le (by linarith)
  refine ⟨bay, ⟨by simpa, fun _ _ => by
    rw [dist_zero_left]; exact sm.trans_le pt_low⟩, ins, fun _ _ => separation hq ht, ?_, ?_, ?_⟩
  · rw [as_holes]
    refine Archipelago.connected isOpen_ball (convex_ball ..).isPreconnected finite_centers
      rad_pos ?_ ?_
    · rintro _ ⟨j, hj, rfl⟩ x hx
      exact ins j hj hx
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ ne
      exact separation hq ht (ne.imp (congrArg _))
  · rw [as_holes]
    intro x hx
    rcases holes_front isOpen_ball finite_centers.isClosed hx with m | ⟨_, ⟨j, hj, rfl⟩, e⟩
    · left; rwa [frontier_ball _ Rp.ne'] at m
    · exact .inr ⟨j, hj, e⟩
  · intro μ law
    exact ⟨law.integrable bay (harm.1.continuousOn.mono frontier_subset_closure),
      law.mean harm.1.continuousOn (harm.1.mono subset_closure) (harm.2.mono subset_closure)⟩

lemma mass (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, log (4*q) ≤ t → t ≤ q →
      ExteriorBallDomain (domain R q t) ∧ 0 ∈ domain R q t ∧
      ∀ μ, HasLaw (domain R q t) 0 μ → μ.real (sphere 0 R) ≤ ε := by
  have tl : Tendsto (fun R => log (R-1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  filter_upwards [eventually_ge_atTop 2, tl.eventually (eventually_ge_atTop (12/ε))]
    with R hR gain q hq t ht htc
  have sh := shore hR hq ht
  refine ⟨bay, sh.center, fun μ law => ?_⟩
  let := law.prob
  let g z := potential q z + 6
  obtain ⟨pi, mean⟩ := sh.potential_mean μ law
  have high : sphere 0 R ⊆ {z | 12/ε ≤ g z} := by
    intro z hz
    have e : ‖z‖ = R := by simpa using hz
    have high := outer (q := q) (z := z) (by linarith)
    rw [e] at high
    exact le_add_of_le_of_nonneg (gain.trans high) (by norm_num)
  have pos : 0 < 12/ε := by positivity
  have gn : 0 ≤ᵐ[μ] g := by
    filter_upwards [law.support] with z hz
    rcases sh.edge hz with m | ⟨j, hj, d⟩
    · exact pos.le.trans (high m)
    · change 0 ≤ potential q z + 6
      linarith only [floor hq ht htc hj d]
  apply (measureReal_mono high).trans
  apply le_of_mul_le_mul_left _ pos
  refine (mul_meas_ge_le_integral_of_nonneg gn (pi.add (integrable_const _)) _).trans ?_
  unfold g
  rw [integral_add pi (integrable_const _), mean,
    integral_const, probReal_univ, one_smul, div_mul_cancel₀ _ he.ne']
  linarith only [(abs_le.mp (head (q := q))).2]

public lemma radial (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, log (4*q) ≤ t → t ≤ q →
    GeometricPeriods R q t ∧ (∀ μ, HasLaw (domain R q t) 0 μ → μ.real (sphere 0 R) < ε/2) ∧
    ∀ f, ChartDisk (domain R q t) 0 f →
      ∀ᶠ r : ℝ in 𝓝[<] 1, Strike ε R q t (fun z => f (r*z)) := by
  filter_upwards [eventually_ge_atTop 2, mass _ (half_pos (half_pos he))]
    with R hR risk q hq t ht htc
  have sh := shore hR hq ht
  have low' μ hl := ((risk q hq t ht htc).2.2 μ hl).trans_lt (half_lt_self (half_pos he))
  refine ⟨sh, low', fun f hf => ?_⟩
  obtain ⟨b, exc⟩ := hf.excursion bay
  have low : circleMeasure.real (b ⁻¹' sphere 0 R) ≤ ε/2 := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable exc.measurable isClosed_sphere.measurableSet]
    exact (low' _ (exc.law sh.center)).le

  filter_upwards [climbs, inner_good hf.holo.continuousOn exc.trace.radial
      (rad_pos (t := t)) (half_pos he)] with r hr hn
  have rn := rings hr
  let h (z : ℂ) := f (r * z)
  have sub : strict q t h ⊆ good q t h := by
    rintro ζ ⟨j, hj, lt⟩; exact ⟨j, hj, lt.le⟩
  suffices cost : circleMeasure.real (strict q t h)ᶜ ≤ ε by
    refine ⟨⟨⟨hf.holo.comp (by fun_prop) (fun _ hz => rn (ball_subset_closedBall hz)),
      hf.holo.continuousOn.comp (by fun_prop) (fun _ hz => rn (closure_ball_subset_closedBall hz))⟩,
      by simp [hf.center], ?_, (measureReal_mono (compl_subset_compl.mpr sub)).trans cost⟩,
      hf.maps.comp rn, cost, events (on_ring hf.holo.continuousOn hr), sub⟩
    exact fun _ hz => mem_closedBall_zero_iff.mpr (hf.maps (rn hz)).1.le

  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add low hn.le).trans (add_halves _).le))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [exc.trace.radial] with ζ hx
  intro no
  rcases sh.edge (hf.shore bay.isOpen hx) with m | ⟨j, hj, e⟩
  · exact .inl m
  right
  change radius t ≤ dist (f (r * (ζ:ℂ))) (b ζ)
  by_contra! close
  refine no ⟨j, hj, (dist_triangle _ (b ζ) _).trans_lt ?_⟩
  rw [e]
  exact (add_lt_add_left close _).trans_le (add_halves _).le

variable [Sail] in
lemma disk (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, log (4*q) ≤ t → t ≤ q →
      ∃ h, Hit ε R q t h := by
  filter_upwards [radial ε he] with R board q hq t ht htc
  obtain ⟨sh, -, strike⟩ := board q hq t ht htc
  obtain ⟨f, hf⟩ := Sail.chart bay sh.center
  obtain ⟨r, hr⟩ := (strike f hf).exists
  exact ⟨_, hr.hit⟩

end

/-! ## Polynomial -/

lemma onLine (y : ℝ) :
    poly (1/2 + Complex.I*y) = -2*(y:ℂ)^2 + Complex.I*y := by
  unfold poly
  linear_combination 2*(y:ℂ)^2*Complex.I_sq

lemma line (z : ℂ) : z = 1 - conj z ↔ z.re = 1/2 := by
  simp [Complex.ext_iff]
  constructor <;> intro <;> linarith

lemma denom :
    poly (pt q j) = (((-2 * j^2:ℤ):ℂ) + Complex.I * ((j*q:ℤ):ℂ)) / ((q^2:ℕ):ℂ) := by
  have h := onLine ((j:ℝ)/q)
  push_cast at h
  rw [pt, h]
  push_cast
  field_simp

lemma holomorphic :
    Differentiable ℂ poly ∧ Differentiable ℂ (fun z => conj (poly (1 - conj z))) := by
  unfold poly
  simp
  fun_prop

lemma poly_zero : poly 0 = 0 := by simp [poly]
lemma poly_one : poly 1 = 1 := by norm_num [poly]

lemma derivative (S : ℝ) : ∀ z ∈ closedBall (0:ℂ) S, ‖deriv poly z‖ ≤ 4*S+1 := by
  intro z hz
  have d : HasDerivAt poly (4*z-1) z := by
    convert! ((hasDerivAt_id' z).pow 2).const_mul 2 |>.sub (hasDerivAt_id' z) using 1
    ring
  rw [d.deriv]
  refine (norm_sub_le ..).trans ?_
  simpa using (mem_closedBall_zero_iff.mp hz)

public lemma reflection : pt q j = 1 - conj (pt q j) := (line _).mpr re_pt

lemma near (hj : j ∈ rows q) (z : ℂ) (δ : ℝ) (hδ : δ ≤ 1)
    (hz : dist z (pt q j) ≤ δ) :
    dist (poly z) (poly (pt q j)) ≤ 10 * δ ∧
    dist (poly (1 - conj z)) (poly (pt q j)) ≤ 10 * δ := by
  have bound (w) (wd : dist w (pt q j) ≤ δ) :
      dist (poly w) (poly (pt q j)) ≤ 10 * δ := by
    have wn := norm_sub_norm_le w (pt q j)
    rw [← dist_eq_norm] at wn
    rw [dist_eq_norm]
    refine ((convex_closedBall ..).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => holomorphic.1 x) (derivative 2)
      (mem_closedBall_zero_iff.mpr ((pt_bound hj).trans (by norm_num)))
      (mem_closedBall_zero_iff.mpr (by linarith [pt_bound hj]))).trans ?_
    exact mul_le_mul (by norm_num) (by rwa [← dist_eq_norm]) (norm_nonneg _) (by norm_num)
  refine ⟨bound _ hz, bound _ ?_⟩
  rwa [reflection, dist_sub_left, Complex.dist_conj_conj]

lemma half_denom (n : ℕ) (a : ℤ) : (a:ℝ) / ((5^n:ℕ):ℝ) ≠ 1/2 := by
  intro e
  push_cast at e
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul] at e
  have f : a*2 = 5^n := by exact_mod_cast e
  obtain ⟨b, bh⟩ := (show Odd (5:ℤ) by decide).pow (n := n)
  omega

/-! ## Scale -/

lemma small (A : ℝ) : Tendsto (fun k => A / sqrt k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop

lemma regime (A : ℝ) (hA : 0 < A) :
    ∀ᶠ k : ℝ in atTop, ∀ q : ℕ, k^2 / A ≤ q → q ≤ k^2 →
    let t := k * sqrt k
    0 < q ∧ log (4*q) ≤ t ∧ t ≤ q ∧ t / q ≤ A / sqrt k := by
  filter_upwards [eventually_gt_atTop 0,
      tendsto_sqrt_atTop.eventually (eventually_ge_atTop A),
      tendsto_sqrt_atTop.eventually (eventually_ge_atTop 4)]
    with k kp ka k4 q lo hi
  have qp : (0:ℝ) < q := lt_of_lt_of_le (by positivity) lo
  refine ⟨by exact_mod_cast qp, ?_, ?_, ?_⟩
  · calc
      _ ≤ log ((2*k)^2) := log_le_log (by positivity) (by linarith only [hi])
      _ ≤ k * sqrt k := by
        rw [log_pow]
        norm_num
        linarith only [log_le_sub_one_of_pos (show 0 < 2*k by positivity),
          mul_le_mul_of_nonneg_left k4 kp.le]
  · refine (le_div_iff₀ hA).mpr ?_ |>.trans lo
    calc
      _ ≤ k * sqrt k * sqrt k := by gcongr
      _ = _ := by rw [mul_assoc, mul_self_sqrt kp.le, sq]
  · rwa [div_le_div_iff₀ qp (sqrt_pos.mpr kp), mul_assoc, mul_self_sqrt kp.le,
      ← sq, mul_comm A, ← div_le_iff₀ hA]

public lemma depth_pos (k : ℝ) (hk : 0 < k) : 0 < depth k := rpow_pos_of_pos hk _

lemma topPower (p : ℕ) (hp : 1 < p) (k : ℝ) (hk : 1 ≤ k) :
    ∃ n : ℕ, (p:ℝ)^n ≤ k^2 ∧ k^2 < (p:ℝ)^(n+1) :=
  exists_nat_pow_near (one_le_pow₀ hk) (by exact_mod_cast hp)

lemma largest (p : ℕ) (hp : 1 < p) (k : ℝ) (m : ℕ) :
    Scale p k m ↔ IsGreatest {n : ℕ | (p:ℝ)^n ≤ k^2} m := by
  have s := pow_right_strictMono₀ (show (1:ℝ) < p by exact_mod_cast hp)
  constructor
  · exact fun h => ⟨h.1, fun _ hn => Nat.lt_succ_iff.mp (s.lt_iff_lt.mp (lt_of_le_of_lt hn h.2))⟩
  · exact fun h => ⟨h.1, lt_of_not_ge fun le => Nat.not_succ_le_self _ (h.2 le)⟩

lemma regimePow (p : ℕ) (hp : 1 < p) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ m, Scale p k m →
      let q := p^m
      0 < q ∧ log (4*(q:ℝ)) ≤ depth k ∧ depth k ≤ q ∧ 0 < depth k / q ∧ depth k / q ≤ δ := by
  have pp : (0:ℝ) < p := by positivity
  filter_upwards [eventually_gt_atTop 0, regime p pp,
    (small p).eventually (ge_mem_nhds hd)] with k kp hk kd m sm
  have hi : ((p^m:ℕ):ℝ) ≤ k^2 := by push_cast; exact sm.1
  have lo : k^2 / p ≤ ((p^m:ℕ):ℝ) := by
    rw [div_le_iff₀ pp, Nat.cast_pow, ← pow_succ]
    exact sm.2.le
  obtain ⟨pos, l, h, u⟩ := hk _ lo hi
  rw [show depth k = k * sqrt k by
    rw [depth, show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add kp, rpow_one, sqrt_eq_rpow]]
  exact ⟨pos, l, h, by positivity, u.trans kd⟩

/-! ## Pair of disks -/

lemma make (p : ℕ) (R : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ {ε k : ℝ}, 0 < k → ∀ {m}, Scale p k m →
      ∀ {h}, Hit ε R (p^m) (depth k) h → Certificate ε R C p k m h := by
  have cb := (isCompact_closedBall (0:ℂ) R)
  obtain ⟨D, d⟩ := (cb.image (holomorphic.1.continuous.norm.max
    holomorphic.2.continuous.norm)).bddAbove
  let C := max D 10
  have cl : 10 ≤ C := le_max_right _ _
  refine ⟨C, by linarith only [cl], fun {ε k} kp {m} sm {h} hh => ?_⟩
  have bounds {z} (hz : z ∈ closedBall 0 1) :
      ‖port h z‖ ≤ C ∧ ‖starboard h z‖ ≤ C := by
    have low := (d (mem_image_of_mem _ (hh.bound hz))).trans (le_max_left D 10)
    exact max_le_iff.mp (by simpa only [port, starboard, Complex.norm_conj] using low)
  refine ⟨sm, hh, ⟨holomorphic.1.comp_diffContOnCl hh.holo,
    holomorphic.2.comp_diffContOnCl hh.holo, by simp [port, hh.center, poly_zero],
    by simp [starboard, hh.center, poly_one],
    fun _ hz => mem_closedBall_zero_iff.mpr (bounds hz).1,
    fun _ hz => mem_closedBall_zero_iff.mpr (bounds hz).2⟩, ?_, ?_, ?_⟩
  · rw [mul_comm, pow_mul, show 4=2*2 from rfl, pow_mul]
    gcongr
    exact sm.1
  · have c : Continuous (fun ζ : Circle => h ζ) :=
      hh.holo.continuousOn_ball.comp_continuous (by fun_prop) (fun _ => by simp)
    exact (events c).1
  · intro ζ j hj close
    obtain ⟨a, b⟩ := near hj _ _ (exp_le_one_iff.mpr (neg_nonpos.mpr (depth_pos k kp).le)) close
    have c := mul_le_mul_of_nonneg_right cl (exp_pos (-depth k)).le
    have e : (p^m)^2 = p^(2*m) := by rw [← pow_mul, mul_comm]
    refine ⟨a.trans c, b.trans c, e, -2*j^2, j*((p^m:ℕ):ℤ), ?_⟩
    rw [denom, mul_comm Complex.I, e, Nat.cast_pow p (2*m)]

lemma certify {ε R C p k m h} (pkt : Certificate ε R C p k m h) :
    Packet p k ε C (port h) (starboard h) (2*m) := by
  obtain ⟨f, g, c, d, b, e⟩ := pkt.fg
  refine ⟨f, g, c, d, b, e, pkt.bound, (measureReal_mono ?_).trans pkt.hit.cost⟩
  intro ζ no
  rintro ⟨j, hj, hw⟩
  obtain ⟨b, c, -, a, w, r⟩ := pkt.close ζ j hj hw
  exact no ⟨a, w, r ▸ b, r ▸ c⟩

variable [Archipelago]

lemma crossing [Sail] : ThetaGates.CoincidenceDiskLaws where
  onLine := onLine
  line := line
  poly_holo := holomorphic
  poly_values := ⟨poly_zero, poly_one⟩
  row_mem _ _ := row
  row_denom _ _ _ := denom
  half_denom := half_denom
  logs := by
    refine ⟨6, fun q hq t ht tj => ⟨head, fun j hj z hz =>
      ⟨floor hq ht tj hj hz, ?_, ?_⟩, fun _ => outer⟩⟩
    · rw [hz]
      have tp : 0 ≤ t := (log_pos (by norm_num)).le.trans (depth_large hq ht)
      exact (mul_le_mul_of_nonneg_right (by norm_num : (-6:ℝ) ≤ -2)
        (by positivity : 0 ≤ t/q)).trans (single hq ht)
    · rw [hz]
      exact log_nonpos rad_pos.le ((rad_small hq ht).le.trans (by norm_num))
  spacing := ⟨4, fun _ hq _ ht _ hj _ hz => ⟨fun _ => gap hq ht hz, rest_spacing hq hj⟩⟩
  small := small
  harmonic := mass
  poly_near _ _ := near
  regime := regime
  disk := disk
  radial ε he := (radial ε he).mono fun _ rad q hq t ht htq f hf =>
    ((rad q hq t ht htq).2.2 f hf).mono fun _ strike => strike.hit
  topPower := topPower
  pair p hp ε he := by
    obtain ⟨R, disks⟩ := (disk ε he).exists
    obtain ⟨C, pos, craft⟩ := make p R
    refine ⟨C, pos, ?_⟩
    filter_upwards [eventually_gt_atTop 0, regimePow p hp 1 zero_lt_one]
      with k kp scale m lo hi
    have sm : Scale p k m := ⟨lo, hi⟩
    obtain ⟨qpos, l, h, -⟩ := scale m sm
    obtain ⟨u, hu⟩ := disks _ qpos _ l h
    have pkt := craft kp sm hu
    obtain ⟨f, g, c, d, b, e⟩ := pkt.fg
    exact ⟨_, port u, starboard u, u, f, g, c, d, b, e, rfl, pkt.bound, rfl, rfl,
      (certify pkt).cost⟩

lemma narrows [Sail] (bays : PlanarBoundaryLaws) : CoincidenceEstimates where
  main := crossing
  bays := bays
  shore hR _ hq _ ht := shore hR hq ht
  spacing _ _ _ := spacing
  reflection _ _ := reflection
  derivative := derivative
  rest hq _ ht _ hj _ := rest hq ht hj
  depth_pos := depth_pos
  largest := largest
  regime := regimePow
  make p _ := make p
  certify := certify
  packets p hp ε he := by
    let := crossing
    obtain ⟨R, pos, pair⟩ := CoincidenceDiskLaws.pair p hp ε he
    refine ⟨R, pos, ?_⟩
    filter_upwards [pair] with k pk m sm
    obtain ⟨_, f, g, _, l, r, a, b, c, d, rfl, e, -, -, cost⟩ := pk m sm.1 sm.2
    exact ⟨f, g, l, r, a, b, c, d, e, cost⟩

end Crossing

public theorem crossingEstimates_holds (bays : PlanarBoundaryLaws) : CoincidenceEstimates :=
  @Crossing.narrows bays.archipelago bays.sail bays

public theorem coincidenceDiskLaws_holds (h : CoincidenceEstimates) : CoincidenceDiskLaws := h.main

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
