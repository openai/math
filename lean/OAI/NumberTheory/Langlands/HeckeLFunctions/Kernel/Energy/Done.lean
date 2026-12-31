module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Defs
public import OAI.NumberTheory.Langlands.Deduction
import OAI.NumberTheory.Langlands.Cyl
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Weight response via the global wave formula -/

public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy

open FundamentalCurve TimeGroup _root_.MeasureTheory _root_.Filter Set
open scoped NNReal ContDiff ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

open Reg

variable {p : TimeGroup K → ℂ}

omit [TopologicalSpace K] in
lemma near_meas : MeasurableSet (near K) :=
  measurableSet_lt (by unfold x; fun_prop) measurable_const

lemma Good.real [Wave K] (hp : Good p) :
    (wt p : ℝ) = 1 + ∫ z in near K, (1 - p z).re ∂Wave.omega K :=
  Real.coe_toNNReal _ <| add_nonneg zero_le_one <| integral_nonneg fun z =>
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hp.norm_le z))

lemma Good.one_le [Wave K] (hp : Good p) : 1 ≤ wt p := by
  rw [← NNReal.coe_le_coe, hp.real, NNReal.coe_one]
  exact le_add_of_nonneg_right <| integral_nonneg fun z =>
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hp.norm_le z))

variable [GalCompact K] [BorelSpace K] [SecondCountableTopology K]
  [Stabilizers K] [HasContact K] [Wave K] [WaveContact K] [Wave.Tails K]

private lemma int_near {p : TimeGroup K → ℂ}
    (hp : CylSmooth p) (hp0 : p 1 = 0) :
    IntegrableOn p (near K) (Wave.omega K) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

  have ht : CylTest (fun z : TimeGroup K => (b (x z) : ℂ)) := cylTest_of_time
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hu := ht.mul_right hp
  have hi := (local_test hu hu.continuous (by simp [hp0])).1
  refine hi.restrict.congr ?_
  filter_upwards [ae_restrict_mem near_meas] with z hz
  have h : x z ∈ Metric.closedBall 0 b.rIn := by
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact le_trans (le_of_lt (show |x z| < 1/2 from hz)) (by norm_num [b])
  simp [b.one_of_mem_closedBall h]

lemma Good.int (hp : Good p) :
    IntegrableOn (fun z => 1 - p z) (near K) (Wave.omega K) :=
  int_near ((cylSmooth_const 1).sub hp.smooth) (by simp [hp.one])

lemma int_abs :
    IntegrableOn (fun z => |x z|) (near K) (Wave.omega K) := by
  have h : CylSmooth (fun z : TimeGroup K => (x z : ℂ)) :=
    cylSmooth_of_time Complex.ofRealCLM.contDiff
  simpa only [IntegrableOn, Complex.norm_real, Real.norm_eq_abs] using (int_near h (by simp [x])).norm

lemma Good.complex (w : Wave.Basic (Wave.L K) (Wave.omega K)) (hp : Good p) :
    (wt p : ℂ) = 1 + ∫ z in near K, 1 - p z ∂Wave.omega K := by
  let f := (near K).indicator fun z => 1 - p z
  have he : (conj (∫ z, f z ∂Wave.omega K)) = ∫ z, f z ∂Wave.omega K := by
    rw [← integral_conj]
    have ht : (fun z => conj (f z)) = (fun z => f z⁻¹) := by
      funext z
      have hn : z⁻¹ ∈ near K ↔ z ∈ near K := by simp [near, x]
      by_cases h : z ∈ near K <;> simp [f, hn, h, hp.inv]
    rw [ht, ← integral_map (by fun_prop)]
    · rw [w.map_inv_eq]
    · exact ((continuous_const.sub hp.smooth.continuous).measurable.indicator
        near_meas).aestronglyMeasurable
  unfold f at he
  rw [integral_indicator near_meas] at he
  rw [hp.real, Complex.ofReal_add, Complex.ofReal_one]
  congr 1
  exact (congrArg Complex.ofReal (integral_re hp.int)).trans (Complex.conj_eq_iff_re.mp he)

lemma response [Absolute K] (m : ArchMass K) (w : Wave.Basic (Wave.L K) (Wave.omega K))
    {h : ℝ → ℂ} (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    ∃ C, ∀ (p : TimeGroup K → ℂ), Good p →
      ‖Wave.L K (fun z => h (x z) * p z) + wt p * h 0‖ ≤ C := by
  let A := 2 * archDist 0 bump
  let g (z : TimeGroup K) := h (x z)
  have hg : CylTest g := cylTest_of_time hc hs
  obtain ⟨C, hC⟩ := bump_bound
  let B (z : TimeGroup K) :=
    ‖clear g z‖ + C * ((near K).indicator (fun a => |x a|) z) * 2 * ‖h 0‖
  have bi : Integrable B (Wave.omega K) :=
    (integrable_clear hg).norm.add
      ((((integrable_indicator_iff near_meas).mpr int_abs).const_mul C |>.mul_const _).mul_const _)
  refine ⟨‖(A + 1) * h 0‖ + ∫ z, B z ∂Wave.omega K, fun p hp => ?_⟩
  let f := g * p
  have hf : CylTest f := hg.mul_right hp.smooth
  have e : f 1 = h 0 := by simp [f, hp.one, g, x]
  let r := (near K).indicator (fun z => 1 - p z)
  have hi := integrable_clear hf
  have hj : Integrable r (Wave.omega K) := (integrable_indicator_iff near_meas).mpr hp.int
  let F z := clear f z + r z * h 0
  have eq : Wave.L K f + wt p * h 0 = (A + 1) * h 0 + ∫ z, F z ∂Wave.omega K := by
    unfold F A
    rw [Absolute.wave hf, (integral_reg m hi).2.2, hp.complex w, e, smul_eq_mul,
      integral_add hi (hj.mul_const _), integral_mul_const]
    unfold r
    rw [integral_indicator near_meas]
    ring
  change ‖Wave.L K f + wt p * h 0‖ ≤ _
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine norm_integral_le_of_norm_le bi (Eventually.of_forall fun z => ?_)
  let I := (near K).indicator (fun _ => (1:ℂ)) z
  have e' : g 1 = h 0 := by simp [g, x]
  have decomp : F z = clear g z * p z + (I - bump (x z)) * (1 - p z) * h 0 := by
    have : r z = I * (1 - p z) := by by_cases hn : z ∈ near K <;> simp [I, r, hn]
    unfold F clear
    rw [e, e', this]
    simp only [f, Pi.mul_apply, x, smul_eq_mul]
    ring
  have iz : ‖I - bump (x z)‖ ≤ C * ((near K).indicator (fun a => |x a|) z) := by
    by_cases hn : z ∈ near K
    · simpa [I, hn, norm_sub_rev] using hC (x z)
    · simp [I, hn, bump_vanish (not_lt.mp hn)]
  have dz : ‖1 - p z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hp.norm_le z])
  rw [decomp]
  grw [norm_add_le, norm_mul, norm_mul, norm_mul, hp.norm_le, mul_one, dz, iz]

@[fun_prop] theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

theorem estimates [Absolute K] (m : ArchMass K)
    (w : Wave.Basic (Wave.L K) (Wave.omega K)) : Estimates K where
  real _ := Good.real
  int _ := Good.int
  response := response m w

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy
