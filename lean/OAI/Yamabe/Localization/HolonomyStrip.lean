module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.Holonomy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.Yamabe.Manifolds.Bundle.TransportVariation
import OAI.Yamabe.Monopole.GaugeGroupAd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import OAI.Yamabe.Manifolds.Lie.Charts
import OAI.Yamabe.Monopole.GaugeLie
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.Yamabe.Manifolds.Lie.Model
import OAI.Yamabe.Manifolds.ChartCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import OAI.Yamabe.Localization.HolonomyDef
import OAI.Yamabe.Manifolds.Bundle.TransportLaws

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

/-! # Integrating velocity bounds on metric groups -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Set Filter Topology MeasureTheory

variable {G : Type} [Group G] [MetricSpace G] [Space G] [LieGroup G]

open scoped LieCharts in
theorem deriv_log {x : ℝ} {s : Set ℝ} {g : ℝ → G}
    (hg : SmoothWithin 1 g s x) :
    HasDerivWithinAt (fun t => Lie.log G ((g x)⁻¹ * g t))
      (Lie.logDerivativeWithin g s x 1) s x := by
  have h := hg.hasFDerivWithinAt_inChart
  rw [leafTargetOn_selfModel] at h
  exact h.hasDerivWithinAt

theorem fence {a b : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a = 0)
    (hw : ContinuousOn w (Icc a b))
    (hlim : ∀ x ∈ Ico a b, ∀ r, w x < r → ∀ᶠ z in 𝓝[>] x, slope f x z < r) :
    f b ≤ ∫ x in a..b, w x := by
  let W : ℝ → ℝ := fun x => w (max a (min b x))
  have hW : Continuous W :=
    hw.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun _ => ⟨le_max_left .., max_le hab (min_le_left ..)⟩)
  have he : EqOn w W (Icc a b) := by
    intro x hx
    simp only [W, min_eq_right hx.2, max_eq_right hx.1]
  let B : ℝ → ℝ := fun x => ∫ t in a..x, W t
  have hB (x : ℝ) : HasDerivAt B (W x) x :=
    intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable ..)
      (hW.stronglyMeasurableAtFilter ..) hW.continuousAt
  rw [intervalIntegral.integral_congr (g := W) (by rwa [uIcc_of_le hab])]
  exact image_le_of_liminf_slope_right_le_deriv_boundary hf
    (show f a ≤ B a by simp [B, ha])
    (fun x _ => (hB x).continuousAt.continuousWithinAt)
    (fun x _ => (hB x).hasDerivWithinAt)
    (fun x hx r hr => (hlim x hx r (by rwa [he (Ico_subset_Icc_self hx)])).frequently)
    (right_mem_Icc.mpr hab)

/-- Bound length in a left-invariant metric by integrating speed in
Lie coordinates. The metric here need not be geodesic. -/
theorem dist_le_int [IsIsometricSMul G G]
    {C : ℝ} (hC : 0 ≤ C)
    (hlog : ∀ᶠ y in 𝓝 (1:G), dist y 1 ≤ C * ‖Lie.log G y‖)
    {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → G} (hg : SmoothOn 1 g (Icc a b))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hle : ∀ x ∈ Icc a b, ‖Lie.logDerivativeWithin g (Icc a b) x 1‖ ≤ w x) :
    dist (g b) (g a) ≤ C * (∫ x in a..b, w x) := by
  rw [← intervalIntegral.integral_const_mul]
  apply fence hab (f := fun t => dist (g t) (g a))
    ((continuous_id.dist continuous_const).comp_continuousOn hg.continuousOn) (dist_self _) (continuousOn_const.mul hw)
  intro x hx r hr
  have hxi := Ico_subset_Icc_self hx
  have hm : Icc a b ∈ 𝓝[>] x :=
    mem_of_superset (Ioc_mem_nhdsGT hx.2) (fun _ hz => ⟨hx.1.trans hz.1.le, hz.2⟩)
  let L : ℝ → Lie G := fun t => Lie.log G ((g x)⁻¹ * g t)
  have hder : HasDerivWithinAt L (Lie.logDerivativeWithin g (Icc a b) x 1) (Ioi x) x :=
    (deriv_log (hg x hxi)).mono_of_mem_nhdsWithin hm
  have h₁ := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hder).norm.const_mul C

  have h₂ : Tendsto (fun t => (g x)⁻¹ * g t) (𝓝[>] x) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      ((hg.continuousOn x hxi).mono_of_mem_nhdsWithin hm).tendsto.const_mul ((g x)⁻¹)
  filter_upwards [self_mem_nhdsWithin, h₂.eventually hlog,
    h₁.eventually (gt_mem_nhds
      ((mul_le_mul_of_nonneg_left (hle x hxi) hC).trans_lt hr))] with z hz hd h
  have hzd : 0 ≤ (z - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (mem_Ioi.mp hz).le)
  rw [← dist_mul_left (g x), mul_inv_cancel_left, mul_one] at hd
  calc
    _ = (z - x)⁻¹ * (dist (g z) (g a) - dist (g x) (g a)) := rfl
    _ ≤ (z - x)⁻¹ * (C * ‖L z‖) := mul_le_mul_of_nonneg_left
      (le_trans (sub_le_iff_le_add.mpr (dist_triangle _ _ _)) hd) hzd
    _ = C * ‖slope L x z‖ := by
      have hL : L x = 0 := by simp [L]
      rw [slope_def_module, hL, sub_zero, norm_smul, Real.norm_of_nonneg hzd]
      ring
    _ < r := h

/-- Local exponential bound on a group with smooth, isometric realization. -/
theorem exp_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) (hf : Smooth ⊤ f) (hiso : Isometry f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : Lie G), dist (Lie.exp G x) 1 ≤ C * ‖x‖ := by
  have hsm : Smooth 1 (f ∘ Lie.exp G) :=
    (hf.comp (Lie.smooth_exp G)).of_le le_top
  obtain ⟨K,t,ht,hK⟩ :=
    hsm.contDiff.contDiffAt.exists_lipschitzOnWith (x := 0)
  refine ⟨K+1, by positivity, ?_⟩
  filter_upwards [ht] with x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (a := (K:ℝ)) zero_le_one) (norm_nonneg _))
  simpa only [Function.comp_apply, Lie.exp_zero, hiso.dist_eq, dist_zero_right]
    using hK.dist_le_mul x hx 0 (mem_of_mem_nhds ht)

open Monopole
open scoped Quaternion

theorem gauLift_exp_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x in 𝓝 (0 : Lie CoveringGaugeGroup), dist (Lie.exp CoveringGaugeGroup x) 1 ≤ C * ‖x‖ := by
  let f : CoveringGaugeGroup → (Fin 3 → ℍ) × ℂ :=
    fun g => (fun i => CoveringGaugeGroup.pr i g, CoveringGaugeGroup.last g)
  apply exp_bound f
  · exact Smooth.prodMk
      (smooth_pi.mpr (fun i => Sp1.smooth_coe.comp (CoveringGaugeGroup.smooth_pr i)))
      (CircleLie.smooth_coe.comp CoveringGaugeGroup.smooth_last)
  · exact fun a b => rfl

end Yamabe.Localization.Holonomy.Transport

/-! # Distances to central elements controlled by covariant derivatives -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Monopole Set Filter Topology
open Bundle

theorem gau_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (1:GaugeGroup), dist y 1 ≤ C * ‖Lie.log GaugeGroup y‖ := by
  obtain ⟨C,hC,he⟩ := gauLift_exp_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [(Lie.tendsto_log GaugeGroup).eventually he, Lie.exp_log_ee GaugeGroup]
    with y hd hy
  have h := (GaugeGroup.metric_proj.dist_le _ _).trans hd
  rwa [map_one, SmoothGroupHom.map_exp, GaugeGroup.dLie_proj, ContinuousLinearMap.id_apply, hy] at h

/-- If `u` is parallel, then the covariant derivative
of any gauge `p`, expressed in the `u` frame, is just the left logarithmic
derivative of the conjugated gauge. -/
theorem leftDW_conj
    {s : Set ℝ} (hs : UniqueDiffOnLeaves s)
    {A : Connection ℝ GaugeGroup} {u : ℝ → GaugeGroup} (hu : (1 : Bundle ℝ GaugeGroup).Parallel A u s)
    {p : ℝ → GaugeGroup} (hp : SmoothOn 1 p s) {x : ℝ} (hx : x ∈ s) :
    Lie.logDerivativeWithin (u⁻¹ * (p * u)) s x 1 =
      Lie.Ad GaugeGroup (u x)⁻¹ (((1 : Bundle ℝ GaugeGroup).potentialWithin p A s x - A x) 1) := by
  have hpu : (1 : Bundle ℝ GaugeGroup).SmoothFrameWithin 1 (p * u) s x :=
    smoothFrameWithin_one.mpr ((hp x hx).gmul (smoothFrameOn_one.mp hu.smoothFrameOn x hx))
  rw [(hu.par x hx).logDerivativeWithin hx hs regularWithin_one hpu,
      potentialWithin_change hx hs regularWithin_one (smoothFrameWithin_one.mpr (hp x hx)) hpu,
      mul_inv_rev, inv_mul_cancel_right]
  change (1 : Bundle ℝ GaugeGroup).potentialWithin u _ s x 1 = _
  nth_rw 1 [← sub_zero ((1 : Bundle ℝ GaugeGroup).potentialWithin u _ s x), ← hu.potential x hx]
  rw [potentialWithin_sub_potentialWithin]
  rfl

theorem dist_center_estimate
    {C : ℝ} (hC : 0 ≤ C)
    (hlog : ∀ᶠ y in 𝓝 (1:GaugeGroup), dist y 1 ≤ C * ‖Lie.log GaugeGroup y‖)
    (hAd : ∀ (g : GaugeGroup) ξ, ‖Lie.Ad GaugeGroup g ξ‖ = ‖ξ‖)
    {a b : ℝ} (hab : a < b)
    {A : Connection ℝ GaugeGroup} {u : ℝ → GaugeGroup} (hu : (1 : Bundle ℝ GaugeGroup).Parallel A u (Icc a b))
    {p : ℝ → GaugeGroup} (hp : SmoothOn 1 p (Icc a b))
    {c : GaugeGroup} (hc : ∀ g, Commute c g)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hle : ∀ x ∈ Icc a b, ‖((1 : Bundle ℝ GaugeGroup).potentialWithin p A (Icc a b) x - A x) 1‖ ≤ w x) :
    |dist (p b) c - dist (p a) c| ≤ C * (∫ x in a..b, w x) := by
  have hs := smoothFrameOn_one.mp hu.smoothFrameOn
  have hs' : SmoothOn 1 (u⁻¹ * (p * u)) (Icc a b) := hs.ginv.gmul (hp.gmul hs)
  have eq (x : ℝ) : dist (p x) c = dist ((u⁻¹ * (p * u)) x) c := by
    simp only [Pi.mul_apply, Pi.inv_apply]
    conv_rhs =>
      rw [← dist_mul_left (u x), mul_inv_cancel_left, ← (hc _).eq, dist_mul_right]
  rw [eq b, eq a]
  refine (abs_dist_sub_le _ _ _).trans ?_
  refine dist_le_int hC hlog hab.le hs' hw ?_
  intro x hx
  rw [leftDW_conj (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc hab)) hu hp hx, hAd]
  exact hle x hx

end Yamabe.Localization.Holonomy.Transport

public section

/-! # Gauge holonomy strip estimate -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Bundle Transport Filter MeasureTheory

local notation "I" => Icc (0:ℝ) 1

private theorem cont_slice {S : Set ℝ} {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (S ×ˢ I)) :
    ContinuousOn (fun r => ∫ t in (0:ℝ)..1, w (r,t)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f (r : S) (t : ℝ) := w (r, projIcc 0 1 zero_le_one t)
  have hc : Continuous (Function.uncurry f) :=
    hw.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      (fun _ => ⟨Subtype.property _,Subtype.property _⟩)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1).congr ?_
  intro r
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp only [f]
  rw [projIcc_of_mem _ ht]

section

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [RegularModel X ⊤] [FiniteDimensional ℝ E]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem curv_adj (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) (s : Set X) (x : X) (u v : E) :
    (1 : Bundle X GaugeGroup).curvatureWithin A s x ![u,v] = (1 : Bundle X AdjointGaugeGroup).curvatureWithin A s x ![u,v] := by
  rw [one_curvatureWithin_apply, one_curvatureWithin_apply, GaugeGroup.lie_ad, AdjointGaugeGroup.lie_ad]

omit [FiniteDimensional ℝ E] in
private theorem loop_variation
    {s : Set X} (hs : UniqueDiffOnLeaves s)
    {A : Connection X GaugeGroup} (hA : (1 : Bundle X GaugeGroup).SmoothConnectionOn 2 A s)
    {S : Set ℝ} (hS : UniqueDiffOnLeaves S)
    {γ : ℝ → ℝ → X} (hγ : SmoothOn 3 (Function.uncurry γ) (S ×ˢ I))
    (hm : MapsTo (Function.uncurry γ) (S ×ˢ I) s)
    (he : ∀ r ∈ S, γ r 1 = γ r 0)
    {r : ℝ} (hr : r ∈ S) :
    let p (r) := holonomy A (γ r)
    let B := Connection.pullWithin (fun r => γ r 0) S A
    ((1 : Bundle ℝ GaugeGroup).potentialWithin p B S r - B r) 1 =
      ∫ t in (0:ℝ)..1, (1 : Bundle X GaugeGroup).forcedTransport A s γ S I 0 r 1 t := by
  intro p B
  have hb : B r = Connection.pullWithin (fun w => γ w 1) S A r :=
    (Connection.pullWithin_congr hr (eventually_mem_nhdsWithin.mono he) rfl).symm
  rw [sub_apply, potentialWithin_congr_right hb]
  exact hA.variation hs regularOn_one hγ hm hS hr 1

private theorem norm_Ad_inv (g : GaugeGroup) (v : GaugeAlgebra) :
    ‖(Lie.Ad GaugeGroup g).symm v‖ = ‖v‖ := by
  rw [← GaugeGroup.norm_ad g]
  exact congrArg norm ((Lie.Ad GaugeGroup g).apply_symm_apply v)

end

/-- Holonomy estimate across a strip of loops. Used with center elements
1 or the spin twist z. The constant does not depend on the manifold. -/
theorem strip :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ E]
      {s : Set X} (_ : UniqueDiffOnLeaves s)
      {A : X → TangentFiber X →L[ℝ] GaugeAlgebra} (_ : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn ⊤ A s)
      {a b : ℝ} (_ : a ≤ b)
      {γ : ℝ × ℝ → X} (_ : SmoothOn ⊤ γ (Icc a b ×ˢ Icc (0:ℝ) 1))
      (_ : MapsTo γ (Icc a b ×ˢ Icc (0:ℝ) 1) s)
      (_ : ∀ r ∈ Icc a b, γ (r,1) = γ (r,0))
      {c : GaugeGroup} (_ : ∀ g, Commute c g)
      {w : ℝ × ℝ → ℝ} (_ : ContinuousOn w (Icc a b ×ˢ Icc (0:ℝ) 1))
      (_ : ∀ u ∈ Icc a b ×ˢ Icc (0:ℝ) 1,
        let x := γ u
        let d := diffWithin γ (Icc a b ×ˢ Icc (0:ℝ) 1) u
        ‖(1 : Bundle X AdjointGaugeGroup).curvatureWithin A s x ![d (0,1), d (1,0)]‖ ≤ w u),
      |dist (holonomy A (fun t => γ (b,t))) c - dist (holonomy A (fun t => γ (a,t))) c| ≤
        C * (∫ r in a..b, ∫ t in (0:ℝ)..1, w (r,t)) := by
  obtain ⟨C,hC,hlog⟩ := gau_log_bound
  refine ⟨C,hC,?_⟩
  intro X E _ _ _ _ _ _ _ s hs A hA a b hab γ hγ hm he c hc w hw hb
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let S := Icc a b
  have hS : UniqueDiffOnLeaves S := uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc hab)
  have ha := (co_gau hs _).mpr hA
  let g (r t : ℝ) := γ (r,t)
  have hp : SmoothOn 1 (fun r => holonomy A (g r)) S := by
    have ht : (1 : Bundle ℝ GaugeGroup).SmoothBundleMapOn 1 ⊤ (fun r => holonomy A (g r)) S :=
      ha.smoothBundleMapOn_parallelTransport (γ := g) hs regularOn_one (hγ.of_le le_top) hm
    exact (smoothFrameOn_one.mp (smoothBundleMapOn_one_left.mp ht)).of_le le_top

  -- Use the parallel frame on the radial segment.
  have hm0 : MapsTo (fun r => (r,(0:ℝ))) S (S ×ˢ I) :=
    fun _ h => ⟨h,left_mem_Icc.mpr zero_le_one⟩
  have hj := ha.admissiblePath hs regularOn_one
    ((hγ.comp (smoothOn_id.prodMk smoothOn_const) hm0).of_le le_top) (hm.comp hm0)
  refine dist_center_estimate hC.le hlog GaugeGroup.norm_ad hab
    (hj.horizontal (convex_Icc ..) hS (left_mem_Icc.mpr hab.le))
    hp hc (cont_slice hw) ?_
  intro r hr
  have ha2 : (1 : Bundle X GaugeGroup).SmoothConnectionOn 2 A s := fun _ hx => (ha _ hx).of_le le_top
  refine le_trans (congrArg norm (loop_variation hs ha2 hS (γ := g)
    (hγ.of_le le_top) hm he hr)).le ?_
  have hw' : ContinuousOn (fun t => w (r,t)) I :=
    hw.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hr,ht⟩)
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall ?_) (hw'.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  dsimp only [forcedTransport]
  rw [norm_Ad_inv, curv_adj]
  exact hb (r,t) ⟨hr, Ioc_subset_Icc_self ht⟩

end Yamabe.Localization.Holonomy

end
end
end OAI
