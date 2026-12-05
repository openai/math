module

public import OAI.Yamabe.Monopole.CalibrationPrescription
public import OAI.Yamabe.Monopole.CalibrationConditions

namespace OAI

/-!
The auxiliary potential and the coercive terms bound the calibration defect uniformly.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction

open Filter Topology
open scoped RealInnerProductSpace ContDiff
open Spinor DualityComponents
open CalibratedOrbit (regularOrbit)

open Metric
open Complex (I)

namespace Parameters

variable (s : Parameters)

public theorem adjusted_gauge (g : CoveringGaugeGroup) (v u : Spinor) :
    adjusted s.phi (gaugeLift g v) (gaugeLift g u) = adjusted s.phi v u :=
  adjusted_equivariant s.good.phi_smooth (gaugeLift g) (ContinuousLinearMap.id ℝ ℂ)
    (s.good.phi_gauge g) (omega_gaugeLift g) v u

private theorem adjusted_at (i : CalibratedOrbit) : adjusted s.phi i.v = 0 :=
  adjusted_zero (s.good.phi_first i)

private def remainder (t h : ℝ) (N : WedgeCoefficients) (v : Spinor) (w : Fin 4 → Spinor) : ℝ :=
  bias h N (adjusted s.phi v) w + s.ε t * s.chi v -
    reserve h (moment v) - 31/32 * kinetic h w

/-! ## Coarse estimate -/

private theorem adjusted_vanish {v : Spinor} (hv : v ∈ CalibratedOrbit.all) :
    adjusted s.phi v = 0 := by
  obtain ⟨i, g, rfl⟩ := Set.mem_iUnion.mp hv
  beta_reduce
  rw [← gaugeLift_eq]
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨u, rfl⟩ := (gaugeLift g).surjective u
  rw [s.adjusted_gauge, s.adjusted_at]
  rfl

private theorem adjusted_bound :
    ∃ T, ∀ v : Spinor, ‖adjusted s.phi v‖ ≤ T * v.distCalibratedOrbits := by
  obtain ⟨T, h⟩ := adjusted_lip s.good.phi_smooth s.good.phi_compact
  refine ⟨T, fun v ↦ ?_⟩
  obtain ⟨x, hx, hd⟩ := CalibratedOrbit.closest_all v
  simpa only [s.adjusted_vanish hx, dist_zero_right, ← hd] using h.dist_le_mul v x

private theorem loss_le (t : ℝ) (v : Spinor) :
    s.ε t * s.chi v ≤ tolerance t * v.distRegularOrbit^2 := by
  rw [ε, mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.scale v) (tolerance_pos t).le

private theorem remainder_coarse (L : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 1 ≤ h → h ≤ L → ∀ t N v w,
      s.remainder t h N v w ≤ A * ‖N‖^2 * v.distCalibratedOrbits^2 + tolerance t * v.distRegularOrbit^2 := by
  obtain ⟨T, hT⟩ := s.adjusted_bound
  refine ⟨16*L^2*T^2, by positivity, fun h hh hu t N v w ↦ ?_⟩
  have hb := bias_bound hh (adjusted s.phi v).le_opNorm N w
  have he : 16*h^2*‖N‖^2*‖adjusted s.phi v‖^2 ≤ 16*L^2*‖N‖^2*(T*v.distCalibratedOrbits)^2 := by
    have h0 : 0 ≤ h := zero_le_one.trans hh
    gcongr
    exact hT v
  unfold remainder
  linear_combination hb + he + s.loss_le t v + reserve_nonneg h (moment v) +
    30/32 * kinetic_nonneg hh w

/-! ## Sharp estimate -/

private theorem remainder_gauge (t h : ℝ) (N : WedgeCoefficients) (g : CoveringGaugeGroup)
    (v : Spinor) (w : Fin 4 → Spinor) :
    s.remainder t h N (gaugeLift g v) (fun i ↦ gaugeLift g (w i)) = s.remainder t h N v w := by
  have ke : kinetic h (fun i ↦ gaugeLift g (w i)) = kinetic h w := by
    simp only [kinetic, ← gaugeLift_smul, ← map_add, norm_gaugeLift]
  unfold remainder
  rw [ke, s.good.chi_gauge]
  simp only [bias, reserve, s.adjusted_gauge, moment_gaugeLift, partB_adLift, partH_adLift,
    crossPart_mapG, norm_mapG_ad]

variable {L δ : ℝ}

private theorem remainder_near_reg (hL : 0 < L) (hδ : 0 < δ) :
    ∃ r > 0, ∀ v : Spinor, v.distRegularOrbit < r →
      ∀ h, 1 ≤ h → h ≤ L → ∀ N, Ramp h N → ∀ t w, s.remainder t h N v w ≤ δ*v.distRegularOrbit^2 := by
  apply near_orbit regularOrbit (fun v d ↦ ∀ h, 1 ≤ h → h ≤ L → ∀ N, Ramp h N →
    ∀ t w, s.remainder t h N v w ≤ δ*d^2)
  have est := sharp_cost (moment_at regularOrbit) s.good.phi_smooth (s.adjusted_at regularOrbit) regA
    s.good.phi_second regA_bound hL hδ
  filter_upwards [est, chi_near_reg s.good] with ξ hx hχ
  intro _ g h hh hu N hN t w
  let w' := fun i ↦ (gaugeLift g).symm (w i)
  have he : w = (fun i ↦ gaugeLift g (w' i)) :=
    funext fun i ↦ ((gaugeLift g).apply_symm_apply (w i)).symm
  rw [he, s.remainder_gauge, remainder, hχ]
  linear_combination hx h hh hu N hN w'

private theorem remainder_sharp (hL : 0 < L) (hδ : 0 < δ) :
    ∃ r > 0, ∀ v : Spinor, v.distRegularOrbit < r →
      ∀ h, 1 ≤ h → h ≤ L → ∀ N, Ramp h N → ∀ t w, s.remainder t h N v w ≤ δ*v.distCalibratedOrbits^2 := by
  obtain ⟨r, hr, h⟩ := s.remainder_near_reg hL hδ
  obtain ⟨r', hr', he⟩ := Spinor.distRegularOrbit_eq_distCalibratedOrbits_small
  refine ⟨_, lt_min hr hr', fun v hv ↦ ?_⟩
  rw [← he v (lt_min_iff.mp hv).2.le]
  exact h v (lt_min_iff.mp hv).1

/-! ## Case split -/

variable {A K r z t h err : ℝ} {N : WedgeCoefficients} {v : Spinor}

private theorem crude (hA : 0 ≤ A) (hc : 2*(A+1) ≤ K) (N : WedgeCoefficients) (v : Spinor) :
    (A * ‖N‖^2 + 1) * v.distRegularOrbit^2 ≤ K * (1 + ‖v‖^2) * (1 + ‖N‖^2) := by
  have hd : v.distRegularOrbit^2 ≤ 2 * (1 + ‖v‖^2) := by
    linear_combination pow_le_pow_left₀ infDist_nonneg (distRegularOrbit_bounds v).1 2 + sq_nonneg (‖v‖-1)
  have hk : 2 * (A * ‖N‖^2 + 1) ≤ K * (1 + ‖N‖^2) := by
    linear_combination (1 + ‖N‖^2)*hc + 2*hA + 2*sq_nonneg ‖N‖
  linear_combination (A * ‖N‖^2 + 1)*hd + (1 + ‖v‖^2)*hk

/-- Coarse and sharp bounds imply the desired estimate with any of
the four types of error. -/
private theorem error_cases
    (hA : 0 ≤ A) (hδ : 0 < δ) (hr : 0 < r)
    (hc : 2*(A+1) ≤ K) (hi : K⁻¹ < r)
    (hk : A*K⁻¹^2 ≤ δ) (hk' : A*(L/8) + 1 ≤ K*r^2) (hu : h ≤ L)
    (coarse : z ≤ A * ‖N‖^2 * v.distCalibratedOrbits^2 + tolerance t * v.distRegularOrbit^2)
    (sharp : v.distRegularOrbit < r → Ramp h N → z ≤ δ*v.distCalibratedOrbits^2)
    (he : ErrorBounds K t h N v err) :
    z ≤ δ * v.distCalibratedOrbits^2 + err := by
  have hK : 0 ≤ K := le_trans (by positivity) hc
  have hc' : z ≤ (A * ‖N‖^2 + 1) * v.distRegularOrbit^2 := by
    linear_combination coarse + v.distRegularOrbit^2*tolerance_le_one t +
      (A * ‖N‖^2) * pow_le_pow_left₀ infDist_nonneg v.distCalibratedOrbits_le_distRegularOrbit 2
  cases he with
  | small hn he =>
    linear_combination coarse + v.distRegularOrbit^2*tolerance_le t + he + v.distCalibratedOrbits^2*hk +
      v.distCalibratedOrbits^2 * A * pow_le_pow_left₀ (norm_nonneg _) hn 2
  | ramp hn he =>
    rcases lt_or_ge v.distRegularOrbit r with hv | hv
    · exact le_add_of_le_of_nonneg (sharp hv hn) (le_trans (by positivity) he)
    · refine le_add_of_nonneg_of_le (by positivity) (hc'.trans (le_trans ?_ he))
      have hl : ‖N‖^2 ≤ L/8 := hn.2.trans (by gcongr)
      linear_combination v.distRegularOrbit^2 * (A*hl + hk' + K * pow_le_pow_left₀ hr.le hv 2)
  | sharp hn hv he =>
    exact le_add_of_le_of_nonneg (sharp (hv.trans_lt hi) hn) he
  | crude he =>
    exact le_add_of_nonneg_of_le (by positivity) ((hc'.trans (crude hA hc N v)).trans he)

private theorem eventually_scaled_inv (A : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K in atTop, A*K⁻¹^2 ≤ δ := by
  have h : Tendsto (fun K : ℝ ↦ A*K⁻¹^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul A
  exact h.eventually (ge_mem_nhds hδ)

private theorem bound_remainder (hL : 0 < L) (hδ : 0 < δ) :
    ∀ᶠ K : ℝ in atTop, ∀ h, 1 ≤ h → h ≤ L → ∀ t N v w {err}, ErrorBounds K t h N v err →
      s.remainder t h N v w ≤ δ * v.distCalibratedOrbits^2 + err := by
  obtain ⟨A, hA, hc⟩ := s.remainder_coarse L
  obtain ⟨r, hr, hs⟩ := s.remainder_sharp hL hδ
  filter_upwards [eventually_ge_atTop (2*(A+1)), eventually_inv_lt hr,
    eventually_scaled_inv A hδ, eventually_ge_atTop ((A*(L/8)+1)/r^2)] with K hc' hi hk hk'
  intro h hh hu t N v w err he
  exact error_cases hA hδ hr hc' hi hk ((div_le_iff₀ (by positivity)).mp hk') hu
    (hc h hh hu t N v w) (fun hv hn ↦ hs v hv h hh hu N hn t w) he

/-! ## Conclusion -/

@[expose] public def toCoefficients (high : ℝ → ℝ) : Coefficients where
  prescription := s.prescription
  potentialCorrection := s.phi
  auxiliaryForm := s.theta
  lowerThreshold := s.low
  estimateConstant := high

private theorem source_eq (h : ℝ) (N : WedgeCoefficients) (v : Spinor) (w : Fin 4 → Spinor)
    (F : DualityComponents GaugeAlgebra) :
    (s.toCoefficients 0).source h N v w F = kinetic h w - 2*‖v‖^2 + 2*⟪DualityComponents.up h F, moment v⟫ -
      bias h N (adjusted s.phi v) w := by
  rw [bias, sub_neg_eq_add]
  rfl

@[expose] public def Defect (L K : ℝ) : Prop :=
  ∀ h, s.low ≤ h → h ≤ L →
    ∀ t N v (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) {err}, ErrorBounds K t h N v err →
      K⁻¹ * (v.distCalibratedOrbits^2 + ∑ i, ‖w i‖^2) ≤
        1 + (s.toCoefficients 0).source h N v w F - ‖partB F‖^2 + ‖F - s.prescription t h v‖^2 + err

public theorem defect (hL : 0 < L) :
    ∀ᶠ K in atTop, s.Defect L K := by
  have hδ : 0 < s.p⁻¹/2 := half_pos (inv_pos.mpr s.p_pos)
  filter_upwards [s.bound_remainder hL hδ, eventually_inv_lt hδ,
    eventually_inv_lt (show (0:ℝ) < 1/16 by norm_num)] with K hp hi hi'
  intro h hl hu t N v w F err he
  have hh := s.one_le_low.trans hl
  have hd := hp h hh hu t N v w he
  unfold remainder at hd
  rw [s.source_eq, prescription]
  have hn : 0 ≤ ∑ i, ‖w i‖^2 := by positivity
  linear_combination
    potential hh (s.p_le hl) (s.ε_pos t) (s.good.chi_range v).1
      ‖v‖ (moment v) (s.grade v) F +
    s.base v + hd + kinetic_lower hh w / 32 +
    v.distCalibratedOrbits^2*hi.le + (∑ i, ‖w i‖^2)*hi'.le

end Parameters
end Yamabe.Monopole.Calibration.Construction

end
end OAI

namespace OAI

/-!
# Packaging calibration data

The construction gives estimates uniformly for the weight in
`[s.low,L]` with any sufficiently large constant. We now choose that
constant as a function of L.
-/

set_option autoImplicit false

namespace Yamabe.Monopole.Calibration.Construction

namespace Parameters

open Filter

variable (s : Parameters)

private structure Bounds (L K : ℝ) : Prop where
  one : 1 ≤ K
  growth : s.Growth (max L s.low) K
  quartic : s.Quartic K
  defect : s.Defect (max L s.low) K
  secondary : s.Secondary (max L s.low) K

private theorem bounds (L : ℝ) : ∃ K, s.Bounds L K := by
  have h : 0 < max L s.low :=
    zero_lt_one.trans_le (s.one_le_low.trans (le_max_right ..))
  apply (show ∀ᶠ K in atTop, s.Bounds L K from ?_).exists
  filter_upwards [eventually_ge_atTop 1, s.growth (max L s.low),
    s.quartic, s.defect h, s.secondary (max L s.low)]
    with K h₁ hg hq hd hs using ⟨h₁, hg, hq, hd, hs⟩

private theorem toCoefficients_good {high : ℝ → ℝ} (b : ∀ L, s.Bounds L (high L)) :
    (s.toCoefficients high).CalibrationConditions where
  smooth_prescription := s.smooth_prescription
  smooth_phi := s.good.phi_smooth
  smooth_tau := adjusted_smooth s.good.phi_smooth
  smooth_theta := s.good.theta_smooth
  prescription_gaugeLift := s.prescription_gauge
  prescription_phase := s.prescription_phase
  prescription_j := s.prescription_j
  phi_gaugeLift := s.good.phi_gauge
  phi_phase := s.good.phi_phase
  phi_j := s.good.phi_j
  tau_gaugeLift := s.adjusted_gauge
  tau_phase z := adjusted_phase s.good.phi_smooth z (s.good.phi_phase z)
  tau_j := adjusted_j s.good.phi_smooth s.good.phi_j
  theta_gaugeLift := s.good.theta_gauge
  theta_phase := s.good.theta_phase
  theta_j := s.good.theta_j
  prescription_reg := s.prescription_reg
  two_le_low := s.two_le_low
  one_le_high L := (b L).one
  norm_prescription {h L} hl hu := (b L).growth h hl (hu.trans (le_max_left ..))
  quartic {h L} hl _ := (b L).quartic h hl
  defect {h L} hl hu t N v w F {_} he :=
    (b L).defect h hl (hu.trans (le_max_left ..)) t N v w F he
  secondary {h L} hl hu := (b L).secondary h hl (hu.trans (le_max_left ..))

end Parameters

public theorem exists_good : ∃ k : Coefficients, k.CalibrationConditions := by
  obtain ⟨_, hs⟩ := exists_orbitFunctions
  obtain ⟨s⟩ := parameters_of hs
  choose high b using s.bounds
  exact ⟨s.toCoefficients high, s.toCoefficients_good b⟩

end Yamabe.Monopole.Calibration.Construction

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.Monopole.Calibration

/-- Existence of algebraic calibration. -/
public theorem coefficients_good : coefficients.CalibrationConditions :=
  coefficients_good_of_exists Construction.exists_good

end Yamabe.Monopole.Calibration

end OAI
