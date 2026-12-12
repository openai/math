module

public import OAI.Yamabe.LowerBound.IdealMetric
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
import OAI.Yamabe.LowerBound.CuspRegularity
import OAI.Yamabe.Surgery.Pants.Surface
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Differentiate.Rules
import OAI.Yamabe.Manifolds.Bundle.CoordinateCurvature

/-!
Computation of the connection and scalar curvature of the cusp metric.
-/

namespace OAI

open Yamabe.Manifolds Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound

section
variable {x : ℝ × ℝ} (hx : 0 < x.1)
include hx

lemma differential_cuspMetric (u v w : ℝ × ℝ) :
    diff (fun z => cuspMetric z v w) x u =
      -(2 * u.1 * v.1 * w.1) / x.1 ^ 3 + 2 * x.1 * u.1 * v.2 * w.2 := by
  simp only [cuspMetric_apply]
  dy
  · field_simp; ring
  all_goals positivity

lemma connection_cuspMetric (u v : ℝ × ℝ) :
    cuspMetric.leviCivita x u v =
      (-u.1 * v.1 / x.1 - x.1 ^ 3 * u.2 * v.2, (u.1 * v.2 + u.2 * v.1) / x.1) := by
  refine (cuspMetric_isGram hx).ext_left fun w => ?_
  have h : cuspMetric.SmoothMetricAt 1 x := (regularAt_cuspMetric hx).of_le le_top
  rw [h.coordinate_koszul, differential_cuspMetric hx, differential_cuspMetric hx, differential_cuspMetric hx, cuspMetric_apply]
  field_simp; ring

lemma differential_cuspConnection (u v w : ℝ × ℝ) :
    diff (fun z => cuspMetric.leviCivita z v w) x u =
      (u.1 * v.1 * w.1 / x.1 ^ 2 - 3 * x.1 ^ 2 * u.1 * v.2 * w.2,
        -u.1 * (v.1 * w.2 + v.2 * w.1) / x.1 ^ 2) := by
  have e : (fun z => cuspMetric.leviCivita z v w) =ᶠ[𝓝 x] fun z =>
      (-v.1 * w.1 / z.1 - z.1 ^ 3 * v.2 * w.2, (v.1 * w.2 + v.2 * w.1) / z.1) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hx)] with y hy using connection_cuspMetric hy v w
  rw [diff_congr e]
  dy
  · congr 1 <;> field_simp <;> ring
  all_goals positivity

lemma curvature_cuspMetric (u v w : ℝ × ℝ) :
    cuspMetric.curvature x u v w = cuspMetric x u w • v - cuspMetric x v w • u := by
  have h : cuspMetric.SmoothMetricAt 2 x := (regularAt_cuspMetric hx).of_le le_top
  rw [h.curvature_normed, differential_cuspConnection hx, differential_cuspConnection hx]
  ext <;> simp [connection_cuspMetric hx, cuspMetric_apply] <;> field_simp <;> ring

public lemma scalar_cuspMetric : cuspMetric.scalar x = -2 := by
  have he : IsGramFrame (cuspMetric x) ![(x.1, 0), (0, x.1⁻¹)] := by
    refine ⟨cuspMetric_isGram hx, fun v => ?_⟩
    ext <;> simp [Fin.sum_univ_two, cuspMetric_apply] <;> field_simp
  rw [Riemannian.scalar_eq_sum he]
  simp [Fin.sum_univ_two, curvature_cuspMetric hx, cuspMetric_apply]
  field_simp; ring

end

open Surgery Pants

/-- Smooth and scalar curvature `-2` everywhere in the interior,
by change of coordinates. -/
public lemma IdealMetric.geometry {m : Riemannian Pants} (h : IdealMetric m) {x : Pants}
    (hx : 0 < boundary x) : m.SmoothMetricAt ⊤ x ∧ m.scalar x = -2 := by
  obtain ⟨f, z, rfl, hz, ⟨g, hfg⟩, he⟩ := h.chart x hx
  have hg := hfg.symm
  have eqn : m =ᶠ[𝓝 (f z)] cuspMetric.pull g := by
    rw [← hfg.eq] at he
    filter_upwards [(hg.of_le (show 1 ≤ _ from le_top)).eventually,
      hg.smoothAt.continuousAt.eventually he] with y hgy ey
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change _ = cuspMetric (g y) _ _
    rw [← ey]
    change _ = m (f (g y)) (diff f _ (diff g y u)) (diff f _ (diff g y v))
    rw [hgy.diff_left, hgy.diff_left, hgy.eq]
  have hz' : 0 < (g (f z)).1 := by rwa [hfg.eq]
  have hi : (diff g (f z)).IsInvertible := ⟨(hg.of_le le_top).diffEquiv, rfl⟩
  refine ⟨?_, ?_⟩
  · exact ((regularAt_cuspMetric hz').pullRiem hg.smoothAt hi.injective).congr_of_eventuallyEq_insert
      (eqn.filter_mono nhdsWithin_le_nhds)
  · rw [Riemannian.scalar_congr eqn,
      Riemannian.scalar_pull (hg.smoothAt.of_le le_top) hi ((regularAt_cuspMetric hz').of_le le_top)]
    exact scalar_cuspMetric hz'

end Yamabe.LowerBound

end OAI
