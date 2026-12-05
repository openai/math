module

public import OAI.Yamabe.Monopole.CalibrationGraded
public import OAI.Yamabe.Monopole.CalibrationConditions
public import OAI.Yamabe.Monopole.CalibrationProjectionAction
public import OAI.Yamabe.Monopole.NormalTubeSurface
public import OAI.Yamabe.Monopole.NormalTubeProjection
public import OAI.Yamabe.Monopole.OrbitMetric
public import OAI.Yamabe.Monopole.CalibrationHessian
public import OAI.Yamabe.Monopole.GaugeCoercive
public import OAI.Yamabe.Monopole.GaugeMomentActions

namespace OAI

/-!
# Globalization of the potential estimate

At each graded representative we prove growth on short normals, using
the Hessian theorem. The zero-penalty estimate uses the classification
theorem. This gives global growth toward the union of orbits after
choosing the penalty sufficiently large.

We also choose the loss scale, and package the surface with the parameters.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction

open Filter Topology
open scoped RealInnerProductSpace ContDiff
open Spinor DualityComponents
open CalibratedOrbit (regularOrbit)

open Metric

/-- Orthogonal to orbit. -/
@[expose] public def Normal (i : CalibratedOrbit) (ξ : Spinor) : Prop :=
  ∀ T, ⟪act T i.v, ξ⟫ = 0

public theorem normal_zero (i : CalibratedOrbit) : Normal i 0 :=
  fun _ ↦ inner_zero_right _

public theorem tendsto_add_zero (x : Spinor) :
    Tendsto (fun ξ ↦ x+ξ) (𝓝 0) (𝓝 x) := by
  simpa using (tendsto_const_nhds (x := x)).add
    (tendsto_id : Tendsto (fun ξ : Spinor ↦ ξ) (𝓝 0) (𝓝 0))

/-- Transfer an eventual predicate on normals (with distance given by the
norm) to a neighborhood of the orbit (using distance to orbit), provided
we can establish it also after gauge action. -/
public theorem near_orbit (i : CalibratedOrbit) (P : Spinor → ℝ → Prop)
    (h : ∀ᶠ ξ in 𝓝 0, Normal i ξ → ∀ g, P (gaugeLift g (i.v + ξ)) ‖ξ‖) :
    ∃ r > 0, ∀ v, infDist v i.orbit < r → P v (infDist v i.orbit) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, fun v hv ↦ ?_⟩
  obtain ⟨g, ξ, he, hd, hn⟩ := i.normal_rep v
  have he' : v = gaugeLift g (i.v + ξ) := by rw [gaugeLift_eq]; exact he
  rw [← hd, he']
  exact h (by rwa [dist_zero_right, hd]) hn g

/-! ## Estimate on the three orbits -/

private theorem grade_norm (i : CalibratedOrbit) :
    ‖GaugeAlgebra.partB i.grade‖ = 1 := by
  rw [GaugeAlgebra.partB, i.grade_B]
  exact GaugeAlgebra.basis.orthonormal.norm_eq_one _

private theorem stab_part (i : CalibratedOrbit) :
    GaugeAlgebra.partH i.stab = i.stab := by
  rw [GaugeAlgebra.parts.right_eq, GaugeAlgebra.partB]
  cases i <;> simp [CalibratedOrbit.stab, GaugeAlgebra.node_basis]

variable {s : OrbitFunctions}

private theorem core_gauge (hs : s.OrbitConditions) (g : CoveringGaugeGroup) (v : Spinor) :
    core ‖gaugeLift g v‖ (moment (gaugeLift g v)) (s.grade (gaugeLift g v)) =
      core ‖v‖ (moment v) (s.grade v) := by
  unfold core
  rw [norm_gaugeLift, moment_gaugeLift, hs.grade_gauge, GaugeAlgebra.partH_adLift,
    partB_adLift, mapG_coord, mapG_coord, CoveringGaugeGroup.inner_ad, CoveringGaugeGroup.norm_ad]

private theorem penalty_gauge (hs : s.OrbitConditions) (g : CoveringGaugeGroup) (v : Spinor) :
    penalty (moment (gaugeLift g v)) (s.chi (gaugeLift g v)) =
      penalty (moment v) (s.chi v) := by
  unfold penalty
  rw [moment_gaugeLift, hs.chi_gauge, partB_adLift, crossPart_mapG, partH_adLift,
    norm_mapG_ad, norm_mapG_ad]

public theorem moment_at (i : CalibratedOrbit) :
    moment i.v = DualityComponents.single 0 (GaugeAlgebra.partB i.grade) := by
  rw [i.moment_v, GaugeAlgebra.partB, i.grade_B]
  apply DualityComponents.ext
  intro j
  fin_cases j <;> simp

public theorem grade_normal (hs : s.OrbitConditions) (i : CalibratedOrbit) :
    ∀ᶠ ξ in 𝓝 0, Normal i ξ → s.grade (i.v + ξ) = i.grade := by
  simpa only [add_sub_cancel_left, Normal] using
    (tendsto_add_zero i.v).eventually (hs.grade_normal i)

private theorem near_growth (hs : s.OrbitConditions) (i : CalibratedOrbit) :
    ∃ r > 0, ∀ v, infDist v i.orbit < r →
      infDist v i.orbit ^ 2 ≤ core ‖v‖ (moment v) (s.grade v) +
        (256 + 8 * ‖i.stab‖) * penalty (moment v) (s.chi v) := by
  apply near_orbit i (fun v d ↦ d^2 ≤ core ‖v‖ (moment v) (s.grade v) +
    (256 + 8 * ‖i.stab‖) * penalty (moment v) (s.chi v))
  have hstab : act i.stab i.v = 0 := by rw [act_eq, i.stab_v, smul_zero]
  have est := growth (moment_at i) i.grade_v (grade_norm i) hstab (stab_part i)
  filter_upwards [est, grade_normal hs i, (tendsto_add_zero i.v).eventually (hs.chi_near i)]
    with ξ h hg hχ
  intro hn g
  rw [core_gauge hs, penalty_gauge hs, hg hn]
  refine h (orbit_hessian i ξ hn) _ (hs.chi_range _).1 ?_
  by_cases hi : i = regularOrbit
  · exact Or.inl (by rw [hi]; rfl)
  · exact Or.inr (hχ.trans (ite_eq_right hi))

private theorem growth_on_orbit (hs : s.OrbitConditions) (x : Spinor) (hx : x ∈ CalibratedOrbit.all) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ᶠ v in 𝓝 x, p⁻¹ * v.distCalibratedOrbits^2 ≤
      core ‖v‖ (moment v) (s.grade v) + p * penalty (moment v) (s.chi v) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r, hr, h⟩ := near_growth hs i
  have hp : 1 ≤ 256 + 8 * ‖i.stab‖ := by linarith [norm_nonneg i.stab]
  refine ⟨_, hp, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with v hv
  refine le_trans ?_ (h v ((infDist_le_dist_of_mem hi).trans_lt hv))
  have hd := i.distCalibratedOrbits_le v
  exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hp))
    (pow_le_pow_left₀ infDist_nonneg hd 2)

/-! ## Off orbit: positivity at zero penalty -/

private theorem sharp_algebra {x y : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ y)
    (hb : 1 - 2*x^2 + y^2 ≤ 0) : x = 1 ∧ y = 1 := by
  have hy : (y-1)^2 ≤ 0 := by linear_combination hb + 2*h
  have he : y = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hy.antisymm (sq_nonneg _)))
  subst y
  have hsq : x^2 = (1:ℝ)^2 := by linarith
  exact ⟨(sq_eq_sq₀ hx zero_le_one).mp hsq, rfl⟩

private theorem positive_off (hs : s.OrbitConditions) (v : Spinor) (hv : v ∉ CalibratedOrbit.all)
    (hp : penalty (moment v) (s.chi v) = 0) :
    0 < core ‖v‖ (moment v) (s.grade v) := by
  obtain ⟨hm, hb, he⟩ := penalty_eq_zero (hs.chi_range v).1 hp ‖v‖ (s.grade v)
  rw [he]
  by_contra! h
  have hr : moment v 1 = 0 := by rw [hm]; simp
  have hi : moment v 2 = 0 := by rw [hm]; simp
  obtain ⟨hx, hy⟩ := sharp_algebra (norm_nonneg _) (CalibratedOrbit.sharp v hb hr hi) h
  exact hv (CalibratedOrbit.classify v hb hr hi hx hy)

/-! ## Global estimate -/

public theorem distRegularOrbit_bounds (v : Spinor) :
    v.distRegularOrbit ≤ ‖v‖ + 1 ∧ ‖v‖ ≤ v.distRegularOrbit + 1 := by
  obtain ⟨x, hx, h⟩ := regularOrbit.closest v
  rw [Spinor.distRegularOrbit, h, ← regularOrbit.norm_eq_one hx, dist_eq_norm]
  exact ⟨norm_sub_le .., sub_le_iff_le_add.mp (norm_sub_norm_le v x)⟩

private theorem growth_infinity (hs : s.OrbitConditions) :
    ∀ᶠ v in cocompact Spinor, v.distCalibratedOrbits^2 ≤
      core ‖v‖ (moment v) (s.grade v) + penalty (moment v) (s.chi v) := by
  obtain ⟨a, ha, hm⟩ := moment_coercive
  have he : ∀ᶠ v in cocompact Spinor, s.grade v = 0 :=
    cocompact_le_coclosedCompact (hasCompactSupport_iff_eventuallyEq.mp hs.grade_compact)
  filter_upwards [he,
      tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ)),
      tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (3/a))]
    with v he hx hfar
  rw [he]
  have hd : v.distCalibratedOrbits ≤ ‖v‖ + 1 := v.distCalibratedOrbits_le_distRegularOrbit.trans (distRegularOrbit_bounds v).1
  exact (pow_le_pow_left₀ infDist_nonneg hd 2).trans
    (core_far ha hx hfar (hs.chi_range v).1 (hm v))

/-- Coercivity with a uniform penalty. -/
private theorem exists_penalty (hs : s.OrbitConditions) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ v : Spinor,
      p⁻¹ * v.distCalibratedOrbits^2 ≤ core ‖v‖ (moment v) (s.grade v) +
        p * penalty (moment v) (s.chi v) := by
  refine uniform_penalty CalibratedOrbit.all ?_ ?_ (continuous_infDist_pt _)
    (fun v ↦ penalty_nonneg _ (hs.chi_range v).1) (positive_off hs)
    (growth_on_orbit hs) (growth_infinity hs)
  · unfold core
    simp_rw [← DualityComponents.proj_apply]
    have := hs.grade_smooth.continuous
    fun_prop
  · unfold penalty
    have := hs.chi_smooth.continuous
    fun_prop

/-! ## Choosing parameters -/

public theorem chi_near_reg (hs : s.OrbitConditions) :
    ∀ᶠ ξ in 𝓝 0, s.chi (regularOrbit.v + ξ) = 0 := by
  simpa using (tendsto_add_zero regularOrbit.v).eventually (hs.chi_near regularOrbit)

private theorem exists_scale (hs : s.OrbitConditions) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ v : Spinor, σ * s.chi v ≤ v.distRegularOrbit^2 := by
  have h : ∃ r > 0, ∀ v : Spinor, v.distRegularOrbit < r → s.chi v = 0 := by
    apply near_orbit regularOrbit (fun v _ ↦ s.chi v = 0)
    filter_upwards [chi_near_reg hs] with ξ h
    intro _ g
    rw [hs.chi_gauge, h]
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r^2, by positivity, fun v ↦ ?_⟩
  rcases lt_or_ge v.distRegularOrbit r with hv | hv
  · rw [h v hv, mul_zero]
    exact sq_nonneg _
  · exact le_trans (mul_le_of_le_one_right (sq_nonneg _) (hs.chi_range v).2)
      (pow_le_pow_left₀ hr.le hv 2)

/-- Parameters of the construction. -/
public structure Parameters extends OrbitFunctions where
  good : toOrbitFunctions.OrbitConditions
  /-- Penalty coefficient. -/
  p : ℝ
  one_le_p : 1 ≤ p
  base (v : Spinor) : p⁻¹ * v.distCalibratedOrbits^2 ≤ core ‖v‖ (moment v) (grade v) +
    p * penalty (moment v) (chi v)
  /-- Scale factor for the tolerance. -/
  σ : ℝ
  σ_pos : 0 < σ
  scale (v : Spinor) : σ * chi v ≤ v.distRegularOrbit^2

public theorem parameters_of (hs : s.OrbitConditions) : Nonempty Parameters := by
  obtain ⟨p, hp, base⟩ := exists_penalty hs
  obtain ⟨σ, hσ, scale⟩ := exists_scale hs
  exact ⟨⟨s, hs, p, hp, base, σ, hσ, scale⟩⟩

end Yamabe.Monopole.Calibration.Construction

end

end OAI
