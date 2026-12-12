module

public import OAI.Yamabe.Conformal.MetricAgreement
public import OAI.Yamabe.Manifolds.LaplacianOperators
import OAI.Yamabe.Manifolds.Bundle.CoordinateCurvature
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature

/-!
# Scalar curvature and gradient norm in charts

Pullback to a chart reduces the curvature calculation to the coordinate
Koszul formula. Contracting its curvature tensor gives the Ricci components
and scalar curvature of the Mathlib metric. The inverse metric also gives
the squared gradient norm. Both expressions are independent of the chart.
-/

namespace OAI

noncomputable section

open Filter Set Topology
open scoped Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

namespace Yamabe.Conformal

open Manifolds Yamabe
open SmoothMetric

/-- Coordinate functional. -/
private abbrev coordProjection (i : Fin 4) : Coord4 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem sum_coords (v : Coord4) : ∑ i, coordProjection i v • e i = v := by
  simpa [coordProjection, e] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem apply_sum_coords (L : Coord4 →L[ℝ] ℝ) (v : Coord4) :
    L v = ∑ i, coordProjection i v * L (e i) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L (sum_coords v).symm

section Matrix

variable {b : Gram Coord4}

private theorem inverse_coefficientMatrix_apply (hb : IsGram b) (i j : Fin 4) :
    (coefficientMatrix b)⁻¹ i j = coordProjection j (b.inverse (coordProjection i)) := by
  have he : (coefficientMatrix b)⁻¹ =
      Matrix.of fun i j => coordProjection j (b.inverse (coordProjection i)) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [coefficientMatrix, Matrix.of_apply, hb.symm _ (e j)]
    rw [← apply_sum_coords, hb.symm, hb.apply_inverse]
    simp [coordProjection, e]
  rw [he]; rfl

/-- Raise the index. -/
private theorem raise_index (hb : IsGram b) (i : Fin 4) (v : Coord4) :
    coordProjection i v = ∑ j, (coefficientMatrix b)⁻¹ i j * b v (e j) := by
  simp only [inverse_coefficientMatrix_apply hb]
  rw [← apply_sum_coords, hb.symm, hb.apply_inverse]

end Matrix

private theorem partialCoord_eq (i : Fin 4) (f : Coord4 → ℝ) (y : Coord4) :
    partialCoord i f y = diff f y (e i) := by
  rw [partialCoord, diff_selfModel]

section Coordinates

variable {y : Coord4} {H : Riemannian Coord4} {m : Coord4 → Mat}
  (h : ∀ᶠ z in 𝓝 y, H.SmoothMetricAt ⊤ z ∧ m z = coefficientMatrix (H z))

include h

/-- Christoffel symbols are precisely connection coefficients. -/
private theorem leviCivita_component (i j k : Fin 4) :
    coordProjection k (H.leviCivita y (e i) (e j)) = christoffel m k i j y := by
  have h1 : H.SmoothMetricAt 1 y := h.self_of_nhds.1.of_le le_top
  have hc (a b) : (fun z => m z a b) =ᶠ[𝓝 y] fun z => H z (e a) (e b) := by
    filter_upwards [h] with z hz
    rw [hz.2]; rfl
  have hc' (a b) : (fun z => m z a b) =ᶠ[𝓝 y] fun z => H z (e b) (e a) := by
    filter_upwards [h] with z hz
    rw [hz.2]
    exact hz.1.isGram.symm _ _
  rw [raise_index h1.isGram, christoffel]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [partialCoord_eq]
  rw [diff_congr (hc' l j), diff_congr (hc i l), diff_congr (hc i j),
    h.self_of_nhds.2, h1.coordinate_koszul]
  ring

private theorem deriv_leviCivita_component (i j k a : Fin 4) :
    coordProjection k (diff (fun z => H.leviCivita z (e i) (e j)) y (e a)) =
      partialCoord a (christoffel m k i j) y := by
  have h2 : H.SmoothMetricAt (1 + 1) y := h.self_of_nhds.1.of_le le_top
  have hc : christoffel m k i j =ᶠ[𝓝 y] fun z => coordProjection k (H.leviCivita z (e i) (e j)) :=
    (eventually_eventually_nhds.mpr h).mono fun _ hz => (leviCivita_component hz i j k).symm
  rw [partialCoord_eq, diff_congr hc]
  exact (diffWithin_clm_apply (mem_univ _) uniqueDiffOnLeaves_univ
    (((h2.smoothAt_leviCivita_normed 1).clm_apply smoothAt_const).clm_apply smoothAt_const)
    (coordProjection k) (e a)).symm

private theorem iterated_leviCivita_component (a i j k : Fin 4) :
    coordProjection k (H.leviCivita y (e a) (H.leviCivita y (e i) (e j))) =
      ∑ l, christoffel m k a l y * christoffel m l i j y := by
  rw [← ContinuousLinearMap.comp_apply, apply_sum_coords]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousLinearMap.comp_apply, leviCivita_component h, leviCivita_component h, mul_comm]

private theorem ricci_contraction (i j : Fin 4) :
    ∑ k, coordProjection k (H.curvature y (e k) (e i) (e j)) = ricci m i j y := by
  have h2 : H.SmoothMetricAt 2 y := h.self_of_nhds.1.of_le le_top
  simp only [ricci, h2.curvature_normed, map_add, map_sub, deriv_leviCivita_component h,
    iterated_leviCivita_component h, Finset.sum_sub_distrib]

private theorem scalar_in_coordinates :
    ∑ i, ∑ j, (m y)⁻¹ i j * ricci m i j y = H.scalar y := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  simp only [← ricci_contraction h, Finset.mul_sum]
  -- Sum over the curvature index first.
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Riemannian.scalar, Riemannian.scalarWithin,
    Gram.trace_of_sum _ (l := coordProjection) sum_coords]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Riemannian.ricciWithin_apply, hb.symm, hb.apply_inverse,
    Gram.trace_of_sum _ (l := coordProjection) sum_coords, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.self_of_nhds.2]
  simp only [inverse_coefficientMatrix_apply hb]
  exact (apply_sum_coords ((coordProjection k).comp (H.curvature y (e k) (e i))) _).symm

private theorem gradSq_in_coordinates (f : Coord4 → ℝ) :
    ∑ i, ∑ j, (m y)⁻¹ i j * partialCoord i f y * partialCoord j f y =
      diff f y ((H y).inverse (diff f y)) := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  rw [h.self_of_nhds.2, apply_sum_coords]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_index hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialCoord_eq, partialCoord_eq, hb.apply_inverse]
  ring

end Coordinates

namespace MetricAgreement

-- Only the following local-manifold hypotheses are needed.
variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]
  [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X] [CompatibleCharts (𝓡 4) X]
  {g : SmoothMetric X} {G : Riemannian X} {x : X} {y : Coord4}

local notation "chart" => chartAt Coord4

private theorem invertible_inverseChartDifferential (hy : y ∈ (chart x).target) :
    (diff (chart x).symm y).IsInvertible :=
  ⟨((localInverse_chart_symm hy).of_le (m := 1) le_top).diffEquiv, rfl⟩

private theorem local_agreement (h : MetricAgreement g G) (hy : y ∈ (chart x).target) :
    ∀ᶠ z in 𝓝 y, (G.pull (chart x).symm).SmoothMetricAt ⊤ z ∧
      g.coeff x z = coefficientMatrix (G.pull (chart x).symm z) := by
  filter_upwards [(chart x).open_target.mem_nhds hy] with z hz
  exact ⟨(h.smooth _).pullRiem (localInverse_chart_symm hz).smoothAt
    (invertible_inverseChartDifferential hz).injective, h.coefficients hz⟩

public theorem scalar_chart (h : MetricAgreement g G) (hy : y ∈ (chart x).target) :
    ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * ricci (g.coeff x) i j y = G.scalar ((chart x).symm y) := by
  rw [scalar_in_coordinates (local_agreement h hy)]
  exact Riemannian.scalar_pull ((localInverse_chart_symm hy).smoothAt.of_le le_top)
    (invertible_inverseChartDifferential hy) ((h.smooth _).of_le le_top)

public theorem scalar (h : MetricAgreement g G) : g.scalarCurvature = G.scalar := by
  funext x
  have hx := mem_chart_source Coord4 x
  rw [scalarCurvature, scalar_chart h ((chart x).map_source hx), (chart x).left_inv hx]

public theorem gradSq_chart (h : MetricAgreement g G) {u : X → ℝ} (hu : Smooth ⊤ u)
    (hy : y ∈ (chart x).target) :
    ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i (u ∘ (chart x).symm) y *
        partialCoord j (u ∘ (chart x).symm) y =
      diff u ((chart x).symm y) (gradient G u ((chart x).symm y)) := by
  rw [gradSq_in_coordinates (local_agreement h hy),
    diff_comp ((hu _).of_le le_top) ((localInverse_chart_symm hy).smoothAt.of_le le_top)]
  have iso : IsGramIso (G.pull (chart x).symm y) (G ((chart x).symm y))
      (diff (chart x).symm y) := Riemannian.pullWithin_iso (invertible_inverseChartDifferential hy)
  rw [ContinuousLinearMap.comp_apply, ← iso.sharp_natural
    (local_agreement h hy).self_of_nhds.1.isGram
    (m := diff u ((chart x).symm y)) (fun _ => rfl)]
  rfl

public theorem gradSq (h : MetricAgreement g G) {u : X → ℝ} (hu : Smooth ⊤ u) (x : X) :
    g.gradSq u x = diff u x (gradient G u x) := by
  have hx := mem_chart_source Coord4 x
  unfold SmoothMetric.gradSq
  rw [gradSq_chart h hu ((chart x).map_source hx), (chart x).left_inv hx]

end MetricAgreement

end Yamabe.Conformal

end

end OAI
