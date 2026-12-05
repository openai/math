module

public import OAI.Yamabe.Monopole.GlobalPotentialEstimate
import OAI.Yamabe.Monopole.LiftedGaugeAdjoint
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace OAI

/-!
# The prescription

We use the parameters from Core to specify the full self-dual curvature.
Here we check equivariance, growth bounds and the secondary estimate.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction

open Filter Topology
open scoped RealInnerProductSpace ContDiff
open Spinor DualityComponents
open CalibratedOrbit (regularOrbit)

open Complex (I)

public theorem eventually_inv_lt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ K : ℝ in atTop, K⁻¹ < a :=
  tendsto_inv_atTop_zero.eventually (gt_mem_nhds ha)

namespace Parameters

variable (s : Parameters)

@[expose] public section

def ε (t : ℝ) : ℝ := tolerance t * s.σ

theorem ε_pos (t : ℝ) : 0 < s.ε t := mul_pos (tolerance_pos t) s.σ_pos

def prescription (t h : ℝ) (v : Spinor) : DualityComponents GaugeAlgebra :=
  prescribe s.p (s.ε t) h (moment v) (s.grade v) (s.chi v)

theorem prescription_reg (t h : ℝ) :
    s.prescription t h regularOrbit.v = DualityComponents.single 0 regularOrbit.grade := by
  have hg := (grade_normal s.good regularOrbit).self_of_nhds (normal_zero _)
  rw [add_zero] at hg
  rw [prescription, moment_at, hg, prescribe_grade]

theorem p_pos : 0 < s.p := zero_lt_one.trans_le s.one_le_p

/-- Lower bound on the weight. -/
def low : ℝ := 10*s.p

theorem two_le_low : 2 ≤ s.low := by
  unfold low
  linarith [s.one_le_p]

theorem one_le_low : 1 ≤ s.low := le_trans (by norm_num) s.two_le_low

theorem p_le {h : ℝ} (hl : s.low ≤ h) : s.p ≤ 0.1*h^2 := by
  have := s.one_le_low.trans hl
  unfold low at hl
  nlinarith

end

public theorem prescription_gauge (t h : ℝ) (g : CoveringGaugeGroup) (v : Spinor) :
    s.prescription t h (gaugeLift g v) = DualityComponents.mapG (CoveringGaugeGroup.ad g) (s.prescription t h v) := by
  simp only [prescription, prescribe, s.good.grade_gauge, s.good.chi_gauge, moment_gaugeLift,
    partB_adLift, partH_adLift, GaugeAlgebra.partH_adLift, up_mapG, norm_mapG_ad,
    map_add, map_smul, mapG_single]

public theorem prescription_phase (t h : ℝ) (z : Circle) (v : Spinor) :
    s.prescription t h ((z : ℂ) • v) = DualityComponents.spin (Sp1.diag z) (s.prescription t h v) := by
  simp only [prescription, prescribe, s.good.grade_phase, s.good.chi_phase, moment_phase,
    partB_spin, partH_spin, up_spin_diag, DualityComponents.norm_spin, map_add, map_smul, spin_diag_single_zero]

public theorem prescription_j (t h : ℝ) (v : Spinor) :
    s.prescription t h (j v) = DualityComponents.spin Sp1.j (s.prescription t h v) := by
  simp only [prescription, prescribe, s.good.grade_j, s.good.chi_j, moment_j, partB_spin,
    partH_spin, up_spin_j, DualityComponents.norm_spin, map_add, map_smul, spin_j_single_zero, map_neg]

public theorem smooth_prescription :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ × Spinor ↦ s.prescription x.1 x.2.1 x.2.2) := by
  have de : ContDiff ℝ ∞ s.ε := contDiff_tolerance.mul contDiff_const
  have dg := s.good.grade_smooth
  have dc := s.good.chi_smooth
  simp only [prescription, prescribe, up_eq]
  apply ContDiff.add
  · fun_prop
  apply ContDiff.add
  · fun_prop
  refine ContDiff.fun_smul ?_ (by fun_prop)
  exact contDiff_stiffness _ (de.comp contDiff_fst) (by fun_prop) (by fun_prop)
    (ContDiff.norm_sq ℝ (by fun_prop)) (fun x ↦ s.ε_pos _) (fun _ ↦ sq_nonneg _)

/-! ## Growth -/

private theorem grade_bound :
    ∃ C, ∀ v, ‖s.grade v‖ ≤ C :=
  s.good.grade_compact.exists_bound_of_continuous s.good.grade_smooth.continuous

@[expose] public def Growth (L K : ℝ) : Prop :=
  ∀ h, s.low ≤ h → h ≤ L → ∀ t v, ‖s.prescription t h v‖ ≤ K * (1 + ‖v‖^2)

public theorem growth (L : ℝ) : ∀ᶠ K in atTop, s.Growth L K := by
  obtain ⟨C, hC⟩ := s.grade_bound
  filter_upwards [eventually_ge_atTop (C + s.p),
    eventually_ge_atTop ((L+1000*L^2) * ‖momentB‖)] with K hK hK'
  intro h hl hu t v
  have hh := s.one_le_low.trans hl
  have h0 : 0 ≤ h := zero_le_one.trans hh
  obtain ⟨hc, hc'⟩ := s.good.chi_range v
  rw [prescription, mul_add, mul_one]
  refine (norm_prescribe s.p_pos.le (s.ε_pos t) hh hc hc' _ _).trans (add_le_add ?_ ?_)
  · exact (add_le_add_left (hC v) _).trans hK
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
    rw [mul_assoc]
    have : 0 ≤ L := h0.trans hu
    gcongr
    exact norm_moment_le _

@[expose] public def Quartic (K : ℝ) : Prop :=
  ∀ h, s.low ≤ h → ∀ t v, K⁻¹ * ‖v‖^4 - K ≤ ⟪s.prescription t h v, moment v⟫

public theorem quartic : ∀ᶠ K in atTop, s.Quartic K := by
  obtain ⟨a, ha, hm⟩ := moment_coercive
  obtain ⟨C, hC⟩ := s.grade_bound
  have ha' : 0 < a^2/2 := by positivity
  filter_upwards [eventually_inv_lt ha', eventually_ge_atTop (C^2/2)] with K hk hk'
  intro h hl t v
  refine le_trans ?_ (inner_prescribe (s.one_le_low.trans hl) (s.good.chi_range v).1 _ _ _ _)
  linear_combination ‖v‖^4*hk.le + hk' +
    pow_le_pow_left₀ (by positivity) (hm v) 2 / 2 +
    pow_le_pow_left₀ (norm_nonneg _) (hC v) 2 / 2

/-! ## Secondary estimate -/

/-- Cost net of the topological baseline and the auxiliary one-form. -/
private def excess (t h : ℝ) (v : Spinor) : ℝ :=
  ‖partH (s.prescription t h v)‖^2 - 2 - 2 * s.theta v (act (s.prescription t h v 0) v - I • v)

private theorem excess_gauge (t h : ℝ) (g : CoveringGaugeGroup) (v : Spinor) :
    s.excess t h (gaugeLift g v) = s.excess t h v := by
  unfold excess
  rw [s.prescription_gauge, partH_adLift, norm_mapG_ad, mapG_coord,
    ← gaugeLift_act, ← gaugeLift_smul, ← map_sub, s.good.theta_gauge]

private theorem grade_H :
    ‖GaugeAlgebra.partH regularOrbit.grade‖^2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, GaugeAlgebra.parts.adj_right, GaugeAlgebra.partH_partH,
    CalibratedOrbit.grade, inner_add_left, inner_add_left]
  simp [GaugeAlgebra.inner_basis_left]
  norm_num

private theorem excess_normal :
    ∀ᶠ ξ in 𝓝 0, Normal regularOrbit ξ → ∀ t h,
      s.excess t h (regularOrbit.v + ξ) = (1000*h^2 * ‖partH (moment (regularOrbit.v + ξ))‖)^2 := by
  filter_upwards [grade_normal s.good regularOrbit, chi_near_reg s.good,
    (tendsto_add_zero regularOrbit.v).eventually s.good.theta_normal]
    with ξ hg hχ hθ
  rw [add_sub_cancel_left] at hθ
  intro hn t h
  rw [excess, hθ hn, prescription, hg hn, hχ, secondary_formula, grade_H]
  ring

private theorem excess_near (L : ℝ) :
    ∃ C, ∃ r > 0, ∀ v : Spinor, v.distRegularOrbit < r →
      ∀ t h, s.low ≤ h → h ≤ L → s.excess t h v ≤ C * v.distRegularOrbit^2 := by
  obtain ⟨A, hA, h⟩ := upper_linear (hasFDerivAt_moment regularOrbit.v)
  refine ⟨(1000*L^2*A)^2, ?_⟩
  apply near_orbit regularOrbit (fun v d ↦ ∀ t h, s.low ≤ h → h ≤ L →
    s.excess t h v ≤ (1000*L^2*A)^2 * d^2)
  filter_upwards [h, s.excess_normal] with ξ hx he
  have hm := (parts.norm_right_le _).trans hx
  rw [map_sub, moment_at, partH_single, GaugeAlgebra.partH_partB, map_zero, sub_zero] at hm
  intro hn g t h hl hu
  have h0 : 0 ≤ h := zero_le_one.trans (s.one_le_low.trans hl)
  rw [s.excess_gauge, he hn, ← mul_pow, mul_assoc (1000*L^2)]
  gcongr

@[expose] public def Secondary (L K : ℝ) : Prop :=
  ∀ h, s.low ≤ h → h ≤ L → ∀ t v,
    ‖partH (s.prescription t h v)‖^2 ≤
      2 + 2 * s.theta v (act (s.prescription t h v 0) v - I • v) + K * (1 + ‖v‖^2) * v.distRegularOrbit^2

public theorem secondary (L : ℝ) : ∀ᶠ K in atTop, s.Secondary L K := by
  obtain ⟨B, r, hr, hn⟩ := s.excess_near L
  obtain ⟨C, hc, hg⟩ := ((eventually_ge_atTop 0).and (s.growth L)).exists
  obtain ⟨T, hT⟩ := s.good.theta_compact.exists_bound_of_continuous s.good.theta_smooth.continuous
  have ht := (norm_nonneg _).trans (hT 0)
  filter_upwards [secondary_far hc ht hr, eventually_ge_atTop B, eventually_ge_atTop 0]
    with K hf hk hk₀
  intro h hl hu t v
  rcases lt_or_ge v.distRegularOrbit r with hv | hv
  · have he := hn v hv t h hl hu
    unfold excess at he
    linear_combination he + v.distRegularOrbit^2*hk + v.distRegularOrbit^2*‖v‖^2*hk₀
  · exact hf (hg h hl hu t v) (hT v) hv (distRegularOrbit_bounds v).2

end Parameters
end Yamabe.Monopole.Calibration.Construction

end

end OAI
