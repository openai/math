module
public import OAI.Yamabe.Localization.PropagationDefs
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.GeometryData
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
import OAI.Yamabe.Localization.SurfacePoincare
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
Apply the plotted sign estimate on the two pants-product blocks. Our plots
are local Fermi charts, taking ones at cuffs for points on the boundary.
Only ordinary smoothness of the metric, not the explicit Fermi expression,
is mathematically necessary; we use that expression for an easy local bound.
-/

noncomputable section
namespace Yamabe.Localization.Propagation

open Filter Set MeasureTheory
open scoped Topology
open Yamabe.Manifolds Yamabe.Surgery

section

open Pants

local notation "Plane" => ℝ × ℝ

private def slice (A : ℝ) (f e : Pants → ℝ) : Prop :=
  ∀ x ∈ interior core, SmoothAt 1 f x ∧ ∀ v,
    (boundary x * Yamabe.Manifolds.diff f x v)^2 ≤ A * e x * metric x v v

private lemma fermi_at {x : Pants} (hx : x ∈ closure (interior core)) :
    ∃ φ z, φ z = x ∧ (∀ᶠ y in 𝓝 z, FermiChart φ y) ∧
      (0 < boundary x ∨ ∀ᶠ y in 𝓝 z, boundary (φ y) = y.1 - z.1) := by
  by_cases hi : x ∈ interior core
  · obtain ⟨φ, z, rfl, h⟩ := exists_fermiChart x
    exact ⟨φ, z, rfl, h, .inl ((interior_boundary _).mp hi)⟩
  have hf : x ∈ frontier core := ⟨closure_mono interior_subset hx, hi⟩
  obtain ⟨i, a, rfl⟩ := (frontier_iff_cuff x).mp hf
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  let z : Plane := (0, t)
  have hz : |z.1| < Klein.width := by simpa [z] using Klein.width_pos
  have band : ∀ᶠ y in 𝓝 z, |y.1| < Klein.width :=
    (continuous_fst.abs.continuousAt).eventually (gt_mem_nhds hz)
  refine ⟨cuffL i, z, rfl, band.mono (fun _ => cuffL_fermiChart i), .inr ?_⟩
  filter_upwards [band] with y hy
  rw [show z.1 = 0 by rfl, sub_zero]
  exact boundary_cuff i hy

private def D (y : Plane) := y.1 ^ 2 + Klein.C ^ 2

private lemma speed_bound (z : Plane) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 z, 1 / D y ≤ K ∧ D y ≤ K := by
  have dp : 0 < D z := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos Klein.C_pos _)
  have dc : ContinuousAt D z :=
    (continuous_fst.continuousAt.pow _).add continuousAt_const
  let K := max (1 / D z) (D z) + 1
  have h₁ : 1 / D z < K := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have h₂ : D z < K := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨K, (dp.trans h₂).le, ?_⟩
  filter_upwards [(continuousAt_const.div dc dp.ne').eventually (gt_mem_nhds h₁),
    dc.eventually (gt_mem_nhds h₂)] with y h g using ⟨h.le, g.le⟩

private lemma speed {A K : ℝ} (hA : 0 ≤ A) {φ : Plane → Pants} {y : Plane}
    (fermi : FermiChart φ y) (hK : 1 / D y ≤ K ∧ D y ≤ K)
    (pos : 0 < boundary (φ y)) {f e : Pants → ℝ}
    (reg : Regular f e) (good : slice A f e) :
    Axial (f ∘ φ) y (boundary (φ y)) (A * K * e (φ y)) := by
  obtain ⟨sa, df⟩ := good _ ((interior_boundary _).mpr pos)
  have sp : SmoothAt 1 φ y := (fermi.la.of_le le_top).smoothAt
  refine ⟨(sa.comp sp).contDiffAt.differentiableAt (by simp), ?_⟩
  intro v hv
  rw [← diff_selfModel, diff_comp sa sp, ContinuousLinearMap.comp_apply]
  refine (df _).trans ?_
  rw [fermi.metric_eq, show A * K * e (φ y) = A * e (φ y) * K by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA (reg.nonneg _))
  rcases hv with rfl | rfl
  · simpa [D] using hK.1
  · simpa [D] using hK.2

private lemma plots {A : ℝ} (hA : 0 ≤ A)
    (x : Pants) (hx : x ∈ closure (interior core)) :
    ∃ φ z O j, φ z = x ∧ Plot metric.volumeMeasure (slice A) boundary φ z O j := by
  obtain ⟨φ, z, rfl, h, side⟩ := fermi_at hx
  obtain ⟨s, hs, inj⟩ := h.self_of_nhds.la.localHomeomorphismAt.exists_injOn
  obtain ⟨O, sub, op, hz⟩ := mem_nhds_iff.mp (inter_mem hs h)
  have la (y) (hy : y ∈ O) : LocalDiffeomorphismAt 1 φ y := (sub hy).2.la.of_le le_top
  have so : SmoothOn 1 φ O := fun y hy => (la y hy).smoothAt.smoothWithin
  have gm : metric.SmoothMetricOn ⊤ (φ '' O) := fun y _ => (metric_good y).smoothFiberMetricWithin
  have di : ∀ y ∈ O, Function.Injective (diffWithin φ O y) := by
    intro y hy
    rw [diffWithin_eq_diff hy (uniqueDiffOnLeaves_of_isOpen op) (la y hy).smoothAt]
    exact (la y hy).diff_bijective.injective
  obtain ⟨j, jc, jp, cov⟩ := Riemannian.exists_cov_haar (volume.prod volume) rfl
    (uniqueDiffOnLeaves_of_isOpen op) op.measurableSet so (inj.mono (fun _ hy => (sub hy).1)) gm di
  refine ⟨φ, z, O, j, rfl, {
    dom := op.mem_nhds hz
    cont := so.continuousOn
    openImg := fun t ht ot => LocalHomeomorphismAt.isOpen_image ot (fun y hy => (la y (ht hy)).localHomeomorphismAt)
    jac := jc
    jac_pos := jp z hz
    change := ?_
    side := side
    speed := ?_
  }⟩
  · exact fun t ht ot F _ => (cov.mono ht ot.measurableSet).integral_image F
  · obtain ⟨K, hK, bound⟩ := speed_bound z
    refine ⟨A * K, mul_nonneg hA hK, ?_⟩
    filter_upwards [h, bound] with y fy by'
    exact fun pos _ _ => speed hA fy by' pos

end

public theorem signEstimate_pants {C c A : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hA : 0 ≤ A) :
    SignEstimate (Pants.metric.volumeMeasure.restrict (interior Pants.core))
      (fun f e => ∀ x ∈ interior Pants.core, SmoothAt 1 f x ∧ ∀ v,
        (Pants.boundary x * Yamabe.Manifolds.diff f x v)^2 ≤ A * e x * Pants.metric x v v) C c := by
  have := Riemannian.SmoothMetric.isLocallyFiniteMeasure Pants.metric_good
  have := Riemannian.SmoothMetric.isOpenPosMeasure Pants.metric_good
  refine signEstimate_of_plots Pants.continuous_boundary ?_ ?_ ?_ (plots hA) hC hc
  · ext x
    exact Pants.interior_boundary x
  · rw [Pants.closure_interior_core]
    exact Pants.isPathConnected_core.isConnected
  · rw [Pants.closure_interior_core]
    exact Pants.isCompact_core

end Yamabe.Localization.Propagation

end
end OAI
