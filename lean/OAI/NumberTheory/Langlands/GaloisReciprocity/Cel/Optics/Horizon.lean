module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Optics.Halo
public import OAI.Analysis.Langlands.LaplaceDecay
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Smooth cutoff and exponential tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open MeasureTheory Set Function Filter Topology
open Complex
open scoped Classical Real ENNReal NNReal ContDiff ComplexConjugate

namespace Optics

open Analysis.Langlands

open ArithmeticIntersections

variable {S : Set Nat.Primes}


def ledge : ℝ := Real.log 2 / 2

lemma ledge_pos : 0 < ledge := half_pos (Real.log_pos (by norm_num))

def horizon (x : ℝ) : ℂ := Real.smoothTransition ((x-ledge) / ledge)

lemma ho_smooth : ContDiff ℝ ∞ horizon :=
  ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma ho_low {x} (h : x ≤ ledge) : horizon x = 0 := by
  rw [horizon,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ledge_pos.le),ofReal_zero]

lemma ho_high {x} (h : Real.log 2 ≤ x) : horizon x = 1 := by
  rw [horizon,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ ledge_pos).mpr (by unfold ledge; linarith)),ofReal_one]

lemma ho_norm x : ‖horizon x‖ ≤ 1 := by
  rw [horizon,Complex.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

def rim := deriv horizon
lemma rim_diff x : HasDerivAt horizon (rim x) x :=
  (ho_smooth.differentiable (by simp) x).hasDerivAt

lemma rim_smooth : ContDiff ℝ ∞ rim := .deriv' (by simpa using ho_smooth)

lemma rim_compact : HasCompactSupport rim := by
  refine .of_support_subset_isCompact
    (isCompact_Icc (a := ledge) (b := Real.log 2)) ?_
  intro x hx
  constructor
  · by_contra! h
    have e : horizon =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iic_mem_nhds h] with y hy using ho_low hy
    exact hx (by rw [rim,e.deriv_eq]; simp)
  · by_contra! h
    have e : horizon =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ici_mem_nhds h] with y hy using ho_high hy
    exact hx (by rw [rim,e.deriv_eq]; simp)

lemma rim_one : laplace rim 0 = 1 := by
  have l : Tendsto horizon atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot ledge).mono fun _ h => (ho_low h).symm)
  have r : Tendsto horizon atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun _ h => (ho_high h).symm)
  rw [laplace_zero,integral_of_hasDerivAt_of_tendsto rim_diff
    (rim_smooth.continuous.integrable_of_hasCompactSupport rim_compact) l r,sub_zero]

def skyline (n : ℕ) (x : ℝ) := horizon x - horizon (x-n)

lemma sky_smooth n : ContDiff ℝ ∞ (skyline n) :=
  ho_smooth.sub (ho_smooth.comp (by fun_prop))

lemma sky_low n {x} (h : x ≤ ledge) : skyline n x = 0 := by
  rw [skyline,ho_low h,ho_low (by linarith),sub_zero]

lemma sky_compact n : HasCompactSupport (skyline n) := by
  refine .of_support_subset_isCompact (isCompact_Icc (a := ledge) (b := Real.log 2+n)) ?_
  intro x hx
  exact ⟨le_of_not_ge (fun h => hx (sky_low n h)), le_of_not_ge (fun h => hx (by
    rw [skyline,ho_high (by linarith),ho_high (by linarith),sub_self]))⟩

def ray (z : ℂ) (x : ℝ) := exp (-z*x)

def streak (z : ℂ) (n : ℕ) (x : ℝ) := ray z x * skyline n x

lemma streak_smooth z n : ContDiff ℝ ∞ (streak z n) :=
  .mul ((contDiff_const.mul ofRealCLM.contDiff).cexp) (sky_smooth n)

lemma streak_compact z n : HasCompactSupport (streak z n) :=
  (sky_compact n).mul_left

lemma streak_low z n (x) (h : x ≤ ledge) : streak z n x = 0 := by
  rw [streak,sky_low n h,mul_zero]

def kernel (d : ℂ) := laplace rim (-d) / d

lemma streak_ft {z : ℂ} (hz : 0 < z.re) (n : ℕ) (t : ℝ) :
    angFT (streak z n) t = (1 - ray (z-I*t) n) * kernel (z-I*t) := by
  rw [← laplace_I_mul]
  change laplace (fun x => exp (-z * x) • skyline n x) _ = _
  rw [laplace_exp_smul,show I*t + -z = -(z-I*t) by ring]
  let d := z-I*t
  have dne : d ≠ 0 := by
    intro e
    have v : 0 < d.re := by simpa [d]
    simp [e] at v
  have ri := laplaceIntegrable_of_compact rim_smooth.continuous rim_compact (-d)
  have hd (x) : HasDerivAt (skyline n) (rim x - rim (x-n)) x :=
    (rim_diff _).sub (HasDerivAt.comp_sub_const x _ (rim_diff _))
  have e := laplace_of_hasDerivAt hd
    (laplaceIntegrable_of_compact (sky_smooth n).continuous (sky_compact n) _)
    (ri.sub (ri.comp_sub_right n))
  rw [laplace_sub ri (ri.comp_sub_right _),laplace_comp_sub_right,neg_neg,
    smul_eq_mul,smul_eq_mul] at e
  change laplace _ (-d) = _ * kernel d
  rw [kernel, ← mul_div_assoc,eq_div_iff dne,mul_comm, ← e,ray]
  push_cast
  ring

lemma norm_ray (z) (x) : ‖ray z x‖ = Real.exp (-z.re*x) := by simp [ray,norm_exp]

lemma streak_limit (z) (x) :
    Tendsto (fun n => streak z n x) atTop (𝓝 (ray z x * horizon x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x-ledge))]
    with n hn
  rw [streak,skyline,ho_low (by linarith : x - n ≤ ledge),sub_zero]

lemma streak_bound z n x : ‖streak z n x‖ ≤ Real.exp (-z.re*x) * 2 := by
  rw [streak,norm_mul,norm_ray,skyline]
  gcongr
  exact (norm_sub_le ..).trans (by linarith [ho_norm x,ho_norm (x-n)])

lemma streak_ft_limit {z : ℂ} (hz : 0 < z.re) (t) :
    Tendsto (fun n => angFT (streak z n) t) atTop (𝓝 (kernel (z-I*t))) := by
  have v : Tendsto (fun n : ℕ => ray (z-I*t) n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_ray]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by simpa))
  simpa [streak_ft hz] using (tendsto_const_nhds (x := (1:ℂ))).sub v |>.mul_const (kernel (z-I*t))

lemma streak_ft_bound {z : ℂ} (hz : 0 < z.re) (n t) :
    ‖angFT (streak z n) t‖ ≤ 2 * ‖kernel (z-I*t)‖ := by
  have e : ‖ray (z-I*t) n‖ ≤ 1 := by
    rw [norm_ray, Real.exp_le_one_iff]; simp; positivity
  rw [streak_ft hz,norm_mul]
  gcongr
  exact (norm_sub_le ..).trans (by simpa using (show 1 + ‖ray (z-I*t) n‖ ≤ 2 by linarith))

end Optics

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
