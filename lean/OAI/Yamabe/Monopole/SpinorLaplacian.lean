module
public import OAI.Yamabe.Monopole.MaximumControl
public import OAI.Yamabe.Monopole.SpinorLaplacianDef
public import OAI.Yamabe.Monopole.MaximumEstimate
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.KineticEnergyDef
import OAI.Yamabe.Dirac.MonopoleWeitzenbock
import OAI.Yamabe.Dirac.LowerOrderTerms
import OAI.Yamabe.Monopole.SpinorLiftLie
import OAI.Yamabe.Monopole.GaugeCoercive
import OAI.Yamabe.Monopole.KineticEnergy
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
import OAI.Yamabe.Manifolds.LaplacianOrthogonal
import OAI.Yamabe.Manifolds.LaplacianMaximum
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-!
The Weitzenböck identity gives an inequality for the Laplacian of the squared spinor norm. At
a maximum it implies a uniform bound and, for the ordinary equation on a manifold with
nonnegative scalar curvature, a vanishing result.
-/

public section
noncomputable section
open Yamabe.Manifolds
open Filter
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Equation

/-! Universal costs: each Clifford factor in an orthonormal frame has
unit norm, and infinitesimal positive-spin acts by quaternion scalar
multiplication. The contractions cost a sum of 4 × 4 terms. -/

private abbrev κ := Dirac.curvatureTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
private abbrev τ := Dirac.twistTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie

private theorem norm_pair (a : ImaginaryQuaternion) (v : Spinor) (i j : Fin 4) :
    ‖Spinor.cliff' (E4.basis i) (Spinor.cliff (E4.basis j) (Spinor.spin.dLie a v))‖ =
      ‖a‖ * ‖v‖ := by
  rw [Spinor.norm_cliff', Spinor.norm_cliff, Spinor.dLie_spin, Spinor.norm_scalar, ImaginaryQuaternion.norm_quat,
    E4.basis.norm_eq_one, E4.basis.norm_eq_one, one_mul, one_mul]

private theorem sum16 {f : Fin 4 → Fin 4 → Spinor} {C : ℝ}
    (h : ∀ i j, ‖f i j‖ ≤ C) : ‖∑ i, ∑ j, f i j‖ ≤ 16*C := by
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, C :=
      norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun j _ => h i j))
    _ = _ := by simp; ring

private theorem κ_bound {F : Alternating E4 ImaginaryQuaternion 2} {C : ℝ} (h : ‖F‖ ≤ C)
    (v : Spinor) :
    ‖κ F v‖ ≤ 8 * (C * ‖v‖) := by
  rw [κ, Dirac.curvatureTerm_apply E4.basis, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [show 8 = (2:ℝ)⁻¹ * 16 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left (sum16 ?_) (by positivity)
  intro i j
  rw [norm_pair]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (norm_nonneg v)
  simpa [Fin.prod_univ_two, E4.basis.norm_eq_one] using F.le_opNorm ![E4.basis i, E4.basis j]

private theorem τ_bound {d : E4 →L[ℝ] ImaginaryQuaternion} {L : E4 →L[ℝ] Spinor} {C e : ℝ}
    (hd : ‖d‖ ≤ C) (hL : ‖L‖ ≤ e) :
    ‖τ d L‖ ≤ 16 * (C * e) := by
  rw [τ, Dirac.twistTerm_apply E4.basis]
  apply sum16
  intro i j
  rw [norm_pair]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) ((norm_nonneg _).trans hd)
  · simpa [E4.basis.norm_eq_one] using d.le_of_opNorm_le hd (E4.basis i)
  · simpa [E4.basis.norm_eq_one] using L.le_of_opNorm_le hL (E4.basis j)

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Equation X} {x : X} {C : ℝ}

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) {z : Configuration X}

include hB hq

omit [RegularModel X ⊤] hB in
private theorem norm_nabla_le :
    ‖q.nabla B z.A z.v x ∘L (q.solderForm x).inverse‖ ≤ √(q.kineticDensity B z x) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.comp_apply]
  apply le_of_sq_le_sq _ (by positivity)
  have hi := (hq.solder x (Set.mem_univ x)).isInvertible
  apply (sq_norm_nabla_le (B := B) (z := z) hi _).trans
  rw [mul_pow, Real.sq_sqrt (q.kineticDensity_nonneg B z x), Equation.metric,
    Solder.metric_apply, hi.self_apply_inverse]
  exact le_of_eq (congrArg _ (real_inner_self_eq_norm_sq v))

private theorem heat_product (hz : B.SmoothConfigAt 2 z x) :
    q.heat z x / 2 =
      ⟪B.positiveSpinors.laplacian q.metric (Connection.push SpinGaugeGroup.pos (q.conn z.A)) z.v x, z.v x⟫ +
        q.kineticDensity B z x := by
  have hi := (hq.solder x (Set.mem_univ x)).isInvertible
  have hc : B.SmoothConnectionAt 1 (q.conn z.A) x :=
    (Bundle.smoothConnectionAt_joinConn_iff ((hB x).of_le le_top)).mpr
      ⟨(hq.alpha x (Set.mem_univ x)).of_le le_top, hz.A.of_le (by decide)⟩
  rw [heat, Bundle.laplacian_norm_sq SpinGaugeGroup.inner_pos ((hB x).of_le le_top) hc hz.v,
    mul_div_cancel_left₀ _ (by norm_num), kineticDensity_eq_hom hi, real_inner_comm]
  rfl

omit hB in
private theorem heat_nonpos (hz : B.SmoothConfigAt 2 z x)
    (hi : Inside x) (hm : IsLocalMax (fun y => ‖z.v y‖) x) :
    q.heat z x ≤ 0 :=
  laplacian_nonpos hi (hq.solder x (Set.mem_univ x)).metric.isGram
    (hz.norm_sq_v.of_le (by decide))
    (Eventually.mono hm fun _ hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)

theorem diff_norm_sq_bound (hz : B.SmoothConfigAt 2 z x) :
    ‖diff (fun y => ‖z.v y‖ ^ 2) x ∘L (q.solderForm x).inverse‖ ≤
      2 * ‖z.v x‖ * Real.sqrt (q.kineticDensity B z x) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [ContinuousLinearMap.comp_apply,
    Bundle.diff_norm_sq SpinGaugeGroup.inner_pos ((hB x).of_le le_top) (q.conn z.A)
      (hz.v.of_le (by decide)),
    norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_inner_le_norm ..).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_nabla_le hq (z := z) (x := x)) u

section Pointwise
variable (hz : B.SmoothConfigAt 2 z x) (hs : q.operator B z =ᶠ[𝓝 x] 0)

include hz hs

private theorem heat_weitzenbock (r : ℝ) :
    q.heat z x / 2 =
      q.kineticDensity B z x + r * q.metric.scalar x / 4 * ‖z.v x‖ ^ 2 +
      ⟪q.prescription x (z.v x), Spinor.moment (z.v x)⟫ +
      ⟪κ (spinCurvature B.rotationBundle q.solderForm q.rotationConnection x - r • spinCurvature B.rotationBundle q.solderForm (q.solderForm.leviCivita B.rotationBundle) x)
        (z.v x), z.v x⟫ -
      ⟪τ (spinDifference B.rotationBundle q.solderForm q.rotationConnection x)
        (q.nabla B z.A z.v x ∘L (q.solderForm x).inverse), z.v x⟫ := by
  have hP : B.rotationBundle.Regular ⊤ := hB.push SpinGaugeGroup.rot
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun y => hq.solder y (Set.mem_univ y)
  rw [heat_product hB hq hz, Dirac.solution_weitzenbock hB hq hz hs]
  rw [map_sub, map_smul, sub_apply, smul_apply, inner_sub_left, κ,
    Dirac.curvatureTerm_spinCurv_leviCivita hP hθ,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, Equation.metric, τ]
  ring

/-- Weitzenböck estimate with general background. -/
theorem heat_ge (hC : 1 ≤ C) (hc : q.ControlAt B.rotationBundle C x) :
    q.kineticDensity B z x + ‖z.v x‖ ^ 4 / C ≤ q.heat z x + maximumBound C := by
  obtain ⟨r, hr, hF⟩ := hc.spin.scalar
  change -C ≤ r * q.metric.scalar x at hr
  refine MaximumBounds.weitzenbock hC (q.kineticDensity_nonneg B z x) hr ?_ (hc.quartic (z.v x))
  have ip {v : Spinor} {c : ℝ} (hv : ‖v‖ ≤ c) :
      |⟪v, z.v x⟫| ≤ c * ‖z.v x‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have hκ := abs_le.mp (ip (κ_bound hF (z.v x)))
  have hτ := abs_le.mp (ip (τ_bound hc.spin.diff (norm_nabla_le hq (z := z) (x := x))))
  linear_combination hκ.1 + hτ.2 - heat_weitzenbock hB hq hz hs r

/-- Weitzenböck identity in the ordinary case. -/
theorem heat_ordinary
    (ha : (q.rotationConnection : Connection X SO4) =ᶠ[𝓝 x] q.solderForm.leviCivita B.rotationBundle) (hr : q.prescription x = Spinor.moment) :
    q.kineticDensity B z x + q.metric.scalar x / 4 * ‖z.v x‖ ^ 2 + ‖q.Fplus B z.A x‖ ^ 2 =
      q.heat z x / 2 := by
  have hd : spinDifference B.rotationBundle q.solderForm q.rotationConnection x = 0 := by simp [spinDifference, ha.eq_of_nhds]
  have hc : spinCurvature B.rotationBundle q.solderForm q.rotationConnection x = spinCurvature B.rotationBundle q.solderForm (q.solderForm.leviCivita B.rotationBundle) x := by
    unfold spinCurvature Bundle.curvature
    rw [Bundle.curvatureWithin_congr (Set.mem_univ x) (ha.filter_mono nhdsWithin_le_nhds)]
  have hF : q.Fplus B z.A x = q.prescription x (z.v x) :=
    ((q.operatorWithin_eq_zero ..).mp hs.eq_of_nhds).1
  rw [heat_weitzenbock hB hq hz hs 1, hF, hr, real_inner_self_eq_norm_sq, hd, hc]
  simp

theorem heat_energy
    (hC : 1 ≤ C) (hc : q.ControlAt B.rotationBundle C x) (hF : ‖q.Fplus B z.A x‖ ≤ C)
    {b : ℝ} (hb : 0 ≤ b)
    (ho : b < 1 →
      (q.rotationConnection : Connection X SO4) =ᶠ[𝓝 x] q.solderForm.leviCivita B.rotationBundle ∧
      q.prescription x = Spinor.moment ∧
      (max (-q.metric.scalar x) 0) ^ 2 ≤ C * b) :
    q.kineticDensity B z x + (‖z.v x‖ ^ 4 + ‖q.Fplus B z.A x‖ ^ 2) / (4*C) + ‖q.Fplus B z.A x‖ ^ 2 ≤
      q.heat z x + energyBound C * b := by
  rcases lt_or_ge b 1 with hlo | hhi
  · obtain ⟨ha, hr, hsc⟩ := ho hlo
    refine MaximumBounds.ordinary_energy hC (q.kineticDensity_nonneg B z x)
      (heat_ordinary hB hq hz hs ha hr) ?_ hb hsc
    have hF : q.Fplus B z.A x = q.prescription x (z.v x) :=
      ((q.operatorWithin_eq_zero ..).mp hs.eq_of_nhds).1
    rw [hF, hr]
    apply MaximumBounds.scale
    intro t
    have h := hc.quartic (t • z.v x)
    rw [hr, real_inner_self_eq_norm_sq, Spinor.moment_smul,
      norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at h
    simpa [mul_pow, Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h
  · exact MaximumBounds.rough_energy hC (pow_le_pow_left₀ (norm_nonneg _) hF 2) hhi
      (heat_ge hB hq hz hs hC hc)

theorem bound_at_max (hC : 1 ≤ C) (hc : q.ControlAt B.rotationBundle C x)
    (hi : Inside x) (hm : IsLocalMax (fun y => ‖z.v y‖) x) :
    ‖z.v x‖ ≤ maxBound C :=
  MaximumBounds.bound hC (q.kineticDensity_nonneg B z x) (heat_nonpos hq hz hi hm)
    (heat_ge hB hq hz hs hC hc)

end Pointwise

omit hB in
theorem continuous_heat (hz : B.SmoothConfig 2 z) :
    Continuous (q.heat z) :=
  (Smooth.laplacian (n := 0)
    (fun x => (hq.solder x (Set.mem_univ x)).metric.of_le le_top)
    hz.norm_sq_v).continuous

omit hB hq [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem via_max [CompactSpace X] (hz : B.SmoothConfig 2 z)
    (h : ∀ x, IsLocalMax (fun y => ‖z.v y‖) x → ‖z.v x‖ ≤ C) :
    ∀ x, ‖z.v x‖ ≤ C := by
  intro x
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ _⟩ hz.norm_v.continuousOn
  exact (hy (Set.mem_univ x)).trans (h y (.of_forall fun w => hy (Set.mem_univ w)))

theorem bound_of_compact [CompactSpace X]
    (hz : B.SmoothConfig 2 z) (hs : q.operator B z = 0)
    (hC : 1 ≤ C) (hc : ∀ x, q.ControlAt B.rotationBundle C x)
    (hb : ∀ x, ¬ Inside x → ‖z.v x‖ ≤ C) :
    ∀ x, ‖z.v x‖ ≤ maxBound C := by
  refine via_max hz (fun x hm => ?_)
  by_cases hi : Inside x
  · exact bound_at_max hB hq (hz x) (.of_eq hs) hC (hc x) hi hm
  exact (hb x hi).trans (le_maxBound hC)

theorem vanish_of_scalar_nonneg [CompactSpace X] [Boundaryless X]
    (ha : q.rotationConnection = q.solderForm.leviCivita B.rotationBundle) (hr : ∀ x, q.prescription x = Spinor.moment)
    (hscalar : ∀ x, 0 ≤ q.metric.scalar x)
    (hz : B.SmoothConfig 2 z) (hs : q.operator B z = 0) :
    z.v = 0 ∧ q.Fplus B z.A = 0 := by
  have hF (x : X) : q.Fplus B z.A x = Spinor.moment (z.v x) := by
    rw [← hr x]
    exact ((q.operatorWithin_eq_zero ..).mp (congrFun hs x)).1
  have hzero : ∀ x, ‖z.v x‖ ≤ 0 := by
    refine via_max hz (fun x hm => ?_)
    have he := heat_ordinary hB hq (hz x) (.of_eq hs) (.of_eq ha) (hr x)
    have hn := heat_nonpos hq (hz x) (Boundaryless.inside x) hm
    have hnF : ‖q.Fplus B z.A x‖ ^ 2 ≤ 0 := by
      linear_combination he + hn/2 + q.kineticDensity_nonneg B z x + ‖z.v x‖^2*hscalar x/4
    rw [hF] at hnF
    have hm0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hnF.antisymm (sq_nonneg _)))
    rw [(Spinor.moment_eq_zero _).mp hm0, norm_zero]
  have hv0 (x : X) : z.v x = 0 := norm_eq_zero.mp ((hzero x).antisymm (norm_nonneg _))
  exact ⟨funext hv0, funext fun x => by rw [hF, hv0, Spinor.moment_zero]; rfl⟩

end Yamabe.Monopole.Equation

end
end
end OAI
