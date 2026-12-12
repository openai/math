module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli
public import OAI.Analysis.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Set Real Metric OAI.Analysis.Harmonic

lemma local_kernel_bound {c z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : dist z c ≤ R / 2) (hw : w ∈ sphere c R) :
    poissonKernel c z w ≤ 4 := by
  rw [mem_sphere, dist_eq_norm] at hw
  rw [dist_eq_norm] at hz
  have hdist : R / 2 ≤ ‖(w - c) - (z - c)‖ :=
    calc _ ≤ ‖w - c‖ - ‖z - c‖ := by rw [hw]; linarith
         _ ≤ _ := norm_sub_norm_le ..
  rw [poissonKernel_def, hw, div_le_iff₀ (sq_pos_of_pos ((half_pos hR).trans_le hdist))]
  linarith [sq_nonneg ‖z - c‖, pow_le_pow_left₀ (half_pos hR).le hdist 2]

lemma local_harnack {f : ℂ → ℝ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Subharmonic f (closedBall c R)) (hn : Subharmonic (-f) (closedBall c R))
    (h0 : ∀ w ∈ sphere c R, 0 ≤ f w) (hz : dist z c ≤ R / 2) :
    f z ≤ 4 * f c := by
  have he := hn.le_avg hR
  rw [← neg_one_smul ℝ f, circleAverage_smul, Pi.smul_apply,
    neg_one_smul, neg_one_smul, neg_le_neg_iff] at he
  have hz' : z ∈ ball c R := hz.trans_lt (half_lt_self hR)
  have hc := hf.continuousOn.mono sphere_subset_closedBall
  calc
    f z ≤ poisson f c R z := hf.le_poisson hR z (ball_subset_closedBall hz')
    _ = circleAverage (poissonKernel c z • f) c R := OAI.Analysis.Harmonic.poisson.of_ball hz'
    _ ≤ circleAverage (fun w => (4 : ℝ) • f w) c R := by
      refine circleAverage_mono (OAI.Analysis.Harmonic.poisson.cInt hc hz')
        ((hc.const_smul (4 : ℝ)).circleIntegrable hR.le) ?_
      rw [abs_of_pos hR]
      exact fun w hw => mul_le_mul_of_nonneg_right (local_kernel_bound hR hz hw) (h0 w hw)
    _ ≤ 4 * f c := by
      rw [circleAverage_fun_smul]
      exact mul_le_mul_of_nonneg_left he (by norm_num)

private lemma arc_harnack {f : ℂ → ℝ} {R : ℝ} {z : ℂ} {N : ℕ}
    (hN : 0 < N) (hr : π / N * ‖z‖ ≤ R / 2)
    (local_le : ∀ w, ‖w‖ = ‖z‖ → ∀ y, dist y w ≤ R / 2 → f y ≤ 4 * f w)
    (θ : Circle) :
    f ((θ : ℂ) * z) ≤ 4 ^ N * f z := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  let d := Circle.exp ((θ : ℂ).arg / N)
  have hd : ‖(d : ℂ) - 1‖ ≤ π / N := by
    rw [Circle.coe_exp, mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    gcongr
    exact Complex.abs_arg_le_pi _
  have he : (d : ℂ) ^ N = θ := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, mul_div_cancel₀ _ hp.ne', ← Circle.coe_exp, Circle.exp_arg]
  rw [← he]
  suffices ∀ j : ℕ, f ((d : ℂ)^j * z) ≤ 4 ^ j * f z by exact this N
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    let w := (d : ℂ)^j * z
    have hw : ‖w‖ = ‖z‖ := by simp [w]
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    refine (local_le w hw _ ?_).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    change dist ((d : ℂ) * w) w ≤ _
    rw [dist_eq_norm, ← sub_one_mul, norm_mul, hw]
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg z)).trans hr

namespace PairedAnnuli

lemma base_harnack (b : PairedAnnuli) {S₀ : ℝ}
    (hS : exp (-S₀) < b.c) (hS' : S₀ ≤ b.S) {f : ℂ → ℝ}
    (hf : Subharmonic f b.base.domain)
    (hn : Subharmonic (-f) b.base.domain)
    (h0 : ∀ w ∈ b.base.domain, 0 ≤ f w)
    {z : ℂ} (hz : ‖z‖ = b.c) (θ : Circle) :
    f ((θ : ℂ) * z) ≤ (factor b.c b.c' S₀ : ℝ) * f z := by
  let D := min (b.c - exp (-S₀)) (b.c' - b.c)
  have hD : 0 < D := lt_min (by linarith) (sub_pos.mpr b.lt_right)
  let N := chainCount b.c b.c' S₀
  have hp : 0 < N := Nat.succ_pos _
  have hr : π / ↑N * ‖z‖ ≤ D / 2 / 2 := by
    have h : 4 * π * b.c ≤ N * D :=
      (div_le_iff₀ hD).mp <| (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Nat.le_succ _))
    rw [hz, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < N)]
    linarith only [h]
  rw [factor]
  push_cast
  refine arc_harnack hp hr ?_ θ
  intro w hw y hy
  have hsub : closedBall w (D / 2) ⊆ b.base.domain := by
    intro v hv
    rw [b.base.mem_domain, low_base, high_base]
    rw [mem_closedBall, dist_eq_norm] at hv
    have hg := (abs_norm_sub_norm_le v w).trans hv
    rw [hw, hz, abs_le] at hg
    constructor
    · apply lt_of_le_of_lt (exp_le_exp.mpr (neg_le_neg hS'))
      linarith only [hg, hD, show D ≤ b.c - exp (-S₀) from min_le_left _ _]
    · linarith only [hg, hD, show D ≤ b.c' - b.c from min_le_right _ _]
  exact local_harnack (half_pos hD) (hf.mono hsub) (hn.mono hsub)
    (fun _ hv => h0 _ (hsub <| sphere_subset_closedBall hv)) hy

open InnerProductSpace

lemma harmonic_depth (b : PairedAnnuli) : HarmonicOnNhd b.depth b.shell := by
  change HarmonicOnNhd (fun z : ℂ =>
    (log b.c' - log (‖z‖ ^ (b.e : ℕ))) / (b.S + log b.c')) _
  simp only [div_eq_inv_mul, ← smul_eq_mul, ← norm_pow]
  intro z hz
  exact ((harmonicAt_const (log b.c')).sub
    ((analyticAt_id.pow (b.e : ℕ)).harmonicAt_log_norm (pow_ne_zero _ (b.ne_zero hz)))).const_smul (c := _)

lemma exterior (b : PairedAnnuli) {z : ℂ} (hz : z ∈ frontier b.domain) :
    ∃ c : ℂ, ∃ R > 0, z ∈ sphere c R ∧ Disjoint (ball c R) b.domain := by
  rcases b.frontier_domain hz with h|h
  · refine ⟨0, b.low, b.low_pos, mem_sphere.mpr (by simpa), disjoint_left.mpr ?_⟩
    intro w hw hwd
    exact not_lt_of_ge (mem_ball_zero_iff.mp hw).le (b.mem_domain.mp hwd).1
  · refine ⟨2 * z, b.high, b.high_pos, ?_, disjoint_left.mpr ?_⟩
    · rw [mem_sphere, dist_comm, dist_eq_norm, two_mul, add_sub_cancel_right, h]
    intro w hw hwd
    have := norm_sub_norm_le (2 * z) w
    rw [norm_mul, h, Complex.norm_ofNat] at this
    rw [mem_ball, dist_comm, dist_eq_norm] at hw
    linarith only [this, hw, (b.mem_domain.mp hwd).2]

end PairedAnnuli

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
