module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Hadamard lemma

A holomorphic function (finite-dimensional source, Banach target) locally
admits a holomorphic divided difference with values in continuous linear maps.
For later use with division arguments, we include auxiliary results on
parametric integration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Set Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

public section

local instance (a b : ℝ) : CompactSpace (uIcc a b) :=
  inferInstanceAs (CompactSpace (Icc _ _))

def intervalCLM (a b : ℝ) : C(uIcc a b, F) →L[ℂ] F :=
  let p : ℝ → uIcc a b := projIcc _ _ inf_le_sup
  LinearMap.mkContinuous
    { toFun := fun f : C(uIcc a b, F) => ∫ t in a..b, f (p t)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_smul c (fun t => f (p t)) }
    |b - a| fun f => by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => f.norm_coe_le_norm _)

set_option backward.isDefEq.respectTransparency false in
theorem intervalCLM_eq {a b : ℝ} (f : C(uIcc a b, F)) (g : ℝ → F)
    (h : ∀ t, f t = g t) : intervalCLM a b f = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr (f := fun t => f (projIcc _ _ inf_le_sup t)) fun t ht => ?_
  simp only [h, projIcc_of_mem _ ht]

section param

variable [FiniteDimensional ℂ E] [CompleteSpace F] {x : E} {U : Set E}

/-- Analytic dependence of a continuous function on parameters. -/
theorem analyticAt_mkD {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : E → K → F}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (ha : ∀ y ∈ U, ∀ k, AnalyticAt ℂ (fun z => f z k) y) (d : C(K, F)) :
    AnalyticAt ℂ (fun y => ContinuousMap.mkD (f y) d) x := by
  rw [analyticAt_continuousMap_iff]
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  refine ⟨(ContinuousMap.continuousOn_mkD_of_uncurry _ _ hc).continuousAt hy, fun k =>
    (ha y (mem_of_mem_nhds hy) k).congr ?_⟩
  filter_upwards [hy] with z hz
  symm
  exact ContinuousMap.mkD_apply_of_continuous
    (hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hz, trivial⟩)

theorem analyticAt_intervalIntegral {a b : ℝ} {f : E → ℝ → F}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ uIcc a b))
    (ha : ∀ y ∈ U, ∀ t ∈ uIcc a b, AnalyticAt ℂ (fun z => f z t) y) :
    AnalyticAt ℂ (fun y => ∫ t in a..b, f y t) x := by
  let g (y : E) (t : uIcc a b) := f y t
  have hg : ContinuousOn (Function.uncurry g) (U ×ˢ univ) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, p.2.2⟩)
  refine (((intervalCLM a b).analyticAt _).comp
    (analyticAt_mkD hU hg (fun y hy t => ha y hy _ t.2) 0)).congr ?_
  filter_upwards [hU] with y hy
  exact intervalCLM_eq _ _ fun t => ContinuousMap.mkD_apply_of_continuous
    (hg.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hy, trivial⟩)

end param

/-- The canonical analytic divided difference obtained by integrating the derivative. -/
def divDiff (f : E → F) (x y : E) : E →L[ℂ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℂ f (AffineMap.lineMap y x t)

variable [CompleteSpace F] {f : E → F} {x y : E} {U : Set E}

@[simp] theorem divDiff_self (f : E → F) (x : E) : divDiff f x x = fderiv ℂ f x := by
  simp [divDiff]

theorem divDiff_apply (hf : AnalyticOnNhd ℂ f U) (h : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) : divDiff f x y (x - y) = f x - f y := by
  let g : ℝ → E := fun t => AffineMap.lineMap y x t
  have gd (t) : HasDerivAt g (x - y) t := by
    simp only [g, AffineMap.lineMap_apply_module']
    simpa using ((hasDerivAt_id' t).smul_const (x - y)).add_const y
  have gm : MapsTo g (uIcc 0 1) U := by
    rw [uIcc_of_le zero_le_one]
    exact h.mapsTo_lineMap hy hx
  have c : ContinuousOn (fun t => fderiv ℂ f (g t)) (uIcc 0 1) :=
    hf.fderiv.continuousOn.comp (fun t _ => (gd t).continuousAt.continuousWithinAt) gm
  calc
    _ = ∫ t in (0:ℝ)..1, fderiv ℂ f (g t) (x - y) :=
      ContinuousLinearMap.intervalIntegral_apply c.intervalIntegrable _
    _ = f (g 1) - f (g 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ g)
        (fun t ht =>
          ((hf _ (gm ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (gd t))
        (c.clm_apply continuousOn_const).intervalIntegrable
    _ = _ := by simp [g]

/-- Factoring a difference by the coordinate differences, locally along the diagonal. -/
theorem divDiff_eventually (hf : AnalyticAt ℂ f x) :
    ∀ᶠ p : E × E in 𝓝 (x, x), divDiff f p.1 p.2 (p.1 - p.2) = f p.1 - f p.2 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr)] with p hp
  exact divDiff_apply (fun _ ht => h ht) (convex_ball ..) hp.1 hp.2

variable [FiniteDimensional ℂ E]

theorem divDiff_analyticOnNhd (hf : AnalyticOnNhd ℂ f U) (h : Convex ℝ U)
    (ho : IsOpen U) :
    AnalyticOnNhd ℂ (fun p : E × E => divDiff f p.1 p.2) (U ×ˢ U) := by
  intro z hz
  apply analyticAt_intervalIntegral ((ho.prod ho).mem_nhds hz)
  · refine hf.fderiv.continuousOn.comp ?_ ?_
    · simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · rw [uIcc_of_le zero_le_one]
      exact fun _ hp => h.mapsTo_lineMap hp.1.2 hp.1.1 hp.2
  · rw [uIcc_of_le zero_le_one]
    intro p hp t ht
    refine (hf.fderiv _ (h.mapsTo_lineMap hp.2 hp.1 ht)).comp
      (f := fun q : E × E => AffineMap.lineMap q.2 q.1 t) ?_
    simp only [AffineMap.lineMap_apply_module, ← Complex.coe_smul]
    exact (analyticAt_const.smul analyticAt_snd).add (analyticAt_const.smul analyticAt_fst)

theorem divDiff_analyticAt (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun p : E × E => divDiff f p.1 p.2) (x, x) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  exact divDiff_analyticOnNhd (fun _ ht => h ht) (convex_ball ..) isOpen_ball _
    ⟨mem_ball_self hr, mem_ball_self hr⟩

end

end OAI.NumberTheory.Transcendence.Analytic
