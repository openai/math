module
public import OAI.Yamabe.Clutching.RadialProjection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.Yamabe.Clutching.RegularZeros
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace OAI

noncomputable section

namespace Yamabe.Clutching.Hopf
open Quaternion Filter ContinuousMap Set Topology MeasureTheory Metric
open scoped Quaternion unitInterval

universe u
variable {X : Type*} [TopologicalSpace X]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem approximate {i : X → E} (hi : IsClosedEmbedding i) (f : C(X, S)) :
    ∃ F : E → ℍ, ContDiff ℝ 1 F ∧
      ∀ q : ℍ, dist 0 q < 1/2 → ∀ x, dist (F (i x) - q) (f x : ℍ) < 1 := by
  let : TietzeExtension.{u} ℍ := TietzeExtension.of_homeo
    (Module.finBasis ℝ ℍ).equivFun.toContinuousLinearEquiv.toHomeomorph
  let f' : C(X, ℍ) := ⟨fun x => f x, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨g, hg⟩ := f'.exists_extension' hi
  obtain ⟨F, hF, hd, -⟩ := g.continuous.exists_contDiff_approx (ε := fun _ => 1/2)
    1 continuous_const (fun _ => by norm_num)
  refine ⟨F, hF, fun q hq x => ?_⟩
  have d := dist_triangle (F (i x) - q) (F (i x)) (g (i x))
  rw [show dist (F (i x) - q) (F (i x)) = dist 0 q by simp [dist_eq_norm]] at d
  rw [← show g (i x) = (f x : ℍ) from congrFun hg x]
  linarith [hd (i x)]

/-- Maps into S³ restricted from lower-dimensional closed sets. -/
public theorem null_lowdim {i : X → E} (hi : IsClosedEmbedding i)
    (hd : Module.finrank ℝ E < 4) (f : C(X, S)) : f.Homotopic 1 := by
  obtain ⟨F, hF, close⟩ := approximate hi f
  have dense := (hF.differentiable_one).dense_compl_range_of_finrank_lt_finrank (by rw [finrank_eq_four]; exact hd)
  obtain ⟨q, hq, hq'⟩ := dense.exists_dist_lt 0 (show (0 : ℝ) < 1/2 by norm_num)
  have nz (x) : F x - q ≠ 0 := sub_ne_zero.mpr (fun e => hq ⟨x,e⟩)
  apply RadiallyHomotopic.of_close _ ((hF.continuous.comp hi.continuous).sub continuous_const) _ (close _ hq')
  refine (RadiallyHomotopic.const (nz 0)).deform
    (fun p => F ((1 - (p.1 : ℝ)) • i p.2) - q)
    ?_ (by simp) (by simp) (fun _ => nz _)
  have ci := hi.continuous
  have c := hF.continuous
  fun_prop

private theorem dense_regular (F : ℍ → ℍ) (hd : Differentiable ℝ F) :
    Dense {q | Regular (fun x => F x - q)} := by
  borelize ℍ
  let s := {x | (fderiv ℝ F x).det = 0}
  have hm : Measure.addHaar (F '' s) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (fun _ h => h)
  apply Measure.dense_of_ae (μ := Measure.addHaar)
  filter_upwards [show (F '' s)ᶜ ∈ ae Measure.addHaar by rwa [mem_ae_iff, compl_compl]]
    with q hq
  intro x hx
  have hx' : (fderiv ℝ F x).det ≠ 0 := fun h => hq ⟨x,h,sub_eq_zero.mp hx⟩
  exact ⟨_, ((fderiv ℝ F x).toLinearMap.equivOfDetNeZero hx').injective,
    (hd x).hasFDerivAt.sub_const q⟩

/-- Continuous maps on S³ are homotopic to powers. -/
public theorem hopf (f : C(S, S)) :
    ∃ n : ℤ, f.Homotopic (ContinuousMap.id S ^ n) := by
  obtain ⟨F, hF, close⟩ := approximate isClosed_sphere.isClosedEmbedding_subtypeVal f
  obtain ⟨q, reg, hq⟩ := (dense_regular F (hF.differentiable (by simp))).exists_dist_lt 0
    (show (0 : ℝ) < 1/2 by norm_num)
  have c : Continuous (fun x => F x - q) := hF.continuous.sub continuous_const
  obtain ⟨n, hn⟩ := power_regular c reg (fun x => RadiallyHomotopic.close (close _ hq x))
  exact ⟨n, hn.of_close (c.comp continuous_subtype_val) _ (close _ hq)⟩

end Yamabe.Clutching.Hopf

end

end OAI
