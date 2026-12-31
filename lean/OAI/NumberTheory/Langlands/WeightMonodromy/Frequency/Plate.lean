module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Cut
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishLaw

/-!
# Un-smoothing

The dyadic estimate for the remainder (no Tate summands), conditional
on the uniform signal estimate for a single test ('plate') and a Fourier toll.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open scoped ContDiff
open Real Filter PNT

def plateBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def plate (α u : ℝ) : ℂ := ((exp ((1 - α) * u) * plateBump u : ℝ) : ℂ)

lemma plate_eq (α : ℝ) {u : ℝ} (h : |u| ≤ 1) :
    plate α u = (exp ((1 - α) * u) : ℝ) := by
  have : u ∈ Metric.closedBall 0 plateBump.rIn := by simpa [plateBump] using h
  rw [plate, plateBump.one_of_mem_closedBall this, mul_one]

lemma plate_small (α u : ℝ) (h : plate α u ≠ 0) : |u| ≤ 2 := by
  have : u ∈ Function.support plateBump :=
    fun he => h (by simp [plate, he])
  rw [plateBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
  exact this.le

lemma plate_family (α : ℝ) : Family {plate α} := by
  have hs : Function.support (plate α) ⊆ Set.Icc (-2) 2 :=
    fun _ hu => abs_le.mp (plate_small α _ hu)
  have hc : HasCompactSupport (plate α) :=
    .of_support_subset_isCompact isCompact_Icc hs
  have hd : ContDiff ℝ ∞ (plate α) :=
    Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ ∞ (fun u => exp ((1-α)*u))).mul
      plateBump.contDiff)
  refine ⟨⟨2, by norm_num, by simpa using hs⟩, by simpa using hd, fun n _ => ?_⟩
  have hnc (n : ℕ) : HasCompactSupport (iteratedDeriv n (plate α)) := by
    induction n with
    | zero => rwa [iteratedDeriv_zero]
    | succ _ ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨K,hk⟩ := (hnc n).exists_bound_of_continuous
    (hd.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top))
  exact ⟨K,(norm_nonneg _).trans (hk 0), by simpa using hk⟩

local notation "S" => ideals ℚ

def normalized (α : ℝ) (a : FinPlace ℚ → ℂ) (v : FinPlace ℚ) : ℂ :=
  ((v.q : ℝ) ^ (-α)) • a v

variable {X α : ℝ} {a : FinPlace ℚ → ℂ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma normalize (t : ℝ) (hX : 1 ≤ X) {v : FinPlace ℚ} (hv : v ∈ between S X) :
    (S).L v • twist S (normalized α a) t v =
      (osc (t * log X) * exp ((1-α)*log X)) *
        (row a (plate α) (log X) v * osc (t * hits (log X) v)) := by
  have xpos : 0 < X := by linarith
  simp [between] at hv
  have qpos : 0 < (v.q : ℝ) := (S).pos v
  have hh : |hits (log X) v| ≤ 1 := by
    have h := log_le_log qpos hv.1
    rw [log_mul (by norm_num) xpos.ne'] at h
    unfold hits
    rw [abs_le]
    constructor
    · linarith [log_le_log xpos hv.2.le]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have amp : (v.q : ℝ) ^ (-α) =
      exp ((1-α)*log X) * exp ((1-α)*hits (log X) v) / v.q := by
    rw [rpow_def_of_pos qpos, ← exp_add, eq_div_iff qpos.ne']
    nth_rw 2 [← exp_log qpos]
    rw [← exp_add, hits]
    congr 1
    ring
  have phase : Complex.exp (Complex.I * t * log v.q) =
      osc (t * log X) * osc (t * hits (log X) v) := by
    rw [← osc_add, hits, ← mul_add, add_sub_cancel, osc, Complex.ofReal_mul, mul_assoc]
  rw [twist, normalized, Size.L, ideals_q, phase, amp, row, plate_eq _ hh,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_div]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma cut_law {K : ℝ} (hk : Toll Cut.tooth K)
    (he : Error {plate α} (α - 1 / 2) (signal a)) :
    Law S (normalized α a) 0 := by
  apply Dyadic.law_zero
  obtain ⟨C,m,hc,he⟩ := he
  have := hk.nonneg
  refine ⟨2 * 21^2 * K * C, m+2, by positivity, fun t X hX => ?_⟩
  rw [zero_mul, sub_zero]
  have xp : 0 < X := by linarith
  have hx := log_nonneg hX
  let s := (S).through (exp (log X + 2))
  have hy : ∀ v ∈ s, hits (log X) v ≤ 2 := by
    intro v hv
    have := (log_le_iff_le_exp ((S).pos v)).mpr ((S).mem_through.mp hv)
    rw [ideals_q] at this
    unfold hits
    linarith
  let M := C * (1+log X)^m * exp ((α-1/2)*log X)
  have hM : 0 ≤ M := by unfold M; positivity
  let w := row a (plate α) (log X)
  have he' (u) : ‖∑ v ∈ s, w v * osc (u * hits (log X) v)‖ ≤ M * logCost u := by
    unfold s w
    rw [← signal_sum (φ := plate α) (fun y h => (abs_le.mp (plate_small α _ h)).2)]
    exact (he _ rfl u _ hx).trans (by unfold M logCost; ring_nf; rfl)
  have bound := Cut.interval_bound hk hy hM he' hX (by linarith : X ≤ 2*X) le_rfl
    (S).pos (fun _ => rfl) t
  have hs : s.filter (fun v => X < (S).q v ∧ ((S).q v : ℝ) ≤ 2*X) = between S X := by
    have hz : 2*X ≤ exp (log X + 2) := by
      rw [exp_add, exp_log xp]
      nlinarith [add_one_le_exp 2]
    ext v
    simp [s, between]
    exact ⟨fun h => h.2.symm, fun h => ⟨h.1.trans hz,h.symm⟩⟩
  rw [hs] at bound
  rw [Finset.sum_congr rfl (fun _ hv => normalize t hX hv), ← Finset.mul_sum,
    norm_mul, norm_mul, osc_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans
  have hsqrt : √X = exp ((1-α)*log X) * exp ((α-1/2)*log X) := by
    rw [← exp_add, sqrt_eq_rpow, rpow_def_of_pos xp]
    congr 1
    ring
  rw [envelope, hsqrt, pow_add]
  unfold M logCost
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
