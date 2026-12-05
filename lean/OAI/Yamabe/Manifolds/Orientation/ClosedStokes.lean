module

public import OAI.Yamabe.Manifolds.Orientation.Integral
import OAI.Yamabe.Manifolds.Orientation.IntegralLinearity
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Alternating.TopFrame
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import OAI.Yamabe.Manifolds.Stokes.CompactForms
public import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.BundleTangentFrame

namespace OAI

/-!
# The interior local case of Stokes

For a compactly supported form on a vector space, the integral of
the exterior derivative vanishes. We use ordinary integration by
parts to set the integral of the full gradient to zero, then alternate.
-/

public section

open Function Filter Set Topology MeasureTheory
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Orientation

open Fredholm

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}

-- A compactly supported C¹ function has gradient integrating to zero
-- against any Haar measure.
omit [CompleteSpace V] in
private theorem integral_fderiv (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fderiv ℝ f) μ ∧ (∫ x, fderiv ℝ f x ∂μ) = 0 := by
  have hfd := hf.continuous_fderiv (by simp)
  have hi : Integrable (fderiv ℝ f) μ :=
    hfd.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  refine ⟨hi, ?_⟩
  ext v
  rw [ContinuousLinearMap.integral_apply hi, zero_apply]
  have hv : Integrable (fun x => fderiv ℝ f x v) μ :=
    (hfd.clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := f) (v := v) (μ := μ)
    (by simp) (by simpa using hv)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.differentiable (by simp) _)
  simpa using h

private theorem stokes_global_vec (o : LinearOrientation E) (hx : Module.finrank ℝ E = n + 1)
    {ω : Form E V n} (hω : Smooth 1 ω) (hc : HasCompactSupport ω) :
    (const o).integralForm univ (exteriorDerivative ω) = 0 := by
  let e := Density.someFrame E (n + 1)
  have he : Bijective e := Density.someFrame_bijective hx
  let μ := (Density.frameBasis e he).addHaar
  obtain ⟨hi, h⟩ := integral_fderiv μ (show ContDiff ℝ 1 ω from hω.contDiff) hc
  let L : (E →L[ℝ] Alternating E V n) →L[ℝ] V :=
    o.sgn e • ((Alternating.evalCol he).toContinuousLinearMap ∘L
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V)
  have eq (x) : (const o x).sgn e • exteriorDerivative ω x (Density.col e) = L (fderiv ℝ ω x) := by
    rw [← Alternating.evalCol_apply he, exteriorDerivative_normed]; rfl
  have hu : Density.UnitFrame μ e := Density.UnitFrame.frameBasis_addHaar e he
  rw [integralForm_eq_integral _ hu MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [eq]
  rw [L.integral_comp_comm hi, h, map_zero]

theorem stokes_vec (o : LinearOrientation E) (hx : Module.finrank ℝ E = n + 1)
    {u : Set E} (hu : IsOpen u) {ω : Form E V n}
    (hω : ((1 : VectorBundle E V).forms n).SmoothSectionOn 1 ω u)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ u) (hsupp : ∀ x ∈ u, x ∉ K → ω x = 0) :
    (const o).integralForm u (exteriorDerivativeWithin ω u) = 0 := by
  let f := u.indicator ω
  have hon (x) (h : x ∈ u) : f =ᶠ[𝓝 x] ω :=
    (hu.eventually_mem h).mono fun _ hy => indicator_of_mem hy _
  have hz (x) (h : x ∉ K) : f x = 0 := by
    by_cases hu : x ∈ u
    · exact (indicator_of_mem hu ω).trans (hsupp x hu h)
    · exact indicator_of_notMem hu ω
  have hoff (x) (h : x ∉ u) : f =ᶠ[𝓝 x] 0 :=
    (hK.isClosed.isOpen_compl.eventually_mem
      (show x ∈ Kᶜ from mt (@hsub x) h)).mono fun _ hy => hz _ hy
  have hf : Smooth 1 f := by
    intro x
    by_cases h : x ∈ u
    · have hw := Bundle.smoothSectionWithin_forms_normed.mp (hω x h)
      exact (hw.smoothAt (hu.mem_nhds h)).congr_of_eventuallyEq (hon x h)
    · exact smoothAt_const.congr_of_eventuallyEq (hoff x h)
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by by_contra h; exact hx (hz _ h))
  calc
    _ = (const o).integralForm u (exteriorDerivative f) := by
      apply integralForm_congr_form _ hu.measurableSet
      intro x h
      rw [exteriorDerivative_congr (hon x h), exteriorDerivativeWithin_of_mem_nhds (hu.mem_nhds h)]
    _ = (const o).integralForm univ (exteriorDerivative f) := by
      apply integralForm_subset_of_zero _ MeasurableSet.univ (subset_univ _)
      intro x h
      rw [exteriorDerivative_congr (hoff x h.2), exteriorDerivative, exteriorDerivativeWithin_zero]
    _ = 0 := stokes_global_vec o hx hf hc

end Yamabe.Manifolds.Orientation

end
end OAI

namespace OAI

/-! # Stokes' theorem without boundary -/

public section

set_option maxSynthPendingDepth 8

open Set Filter Topology Function
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Stokes

universe u v

venues.{u, v} X E

variable {o : Orientation X} {s : Set X}

include E in
omit [MeasurableSpace X] [BorelSpace X] in
/-- A variant of cutoff adapted to splitting an integral. -/
theorem cutoff_split {K u : Set X} (hK : IsClosed K) (hu : ∀ x ∈ K, u ∈ 𝓝 x) :
    ∃ χ : X → ℝ, SmoothOn 1 χ s ∧ SmoothOn 1 (fun x => 1 - χ x) s ∧ tsupport χ ⊆ u ∧
      tsupport (fun x => 1 - χ x) ⊆ Kᶜ := by
  obtain ⟨χ, hχ, h₀, h₁, _⟩ := cutoff 1 hK hu
  refine ⟨χ, hχ.smoothOn, smoothOn_const.sub hχ.smoothOn, h₀, fun x hx hk => ?_⟩
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [h₁ x hk] with y hy using sub_eq_zero.mpr hy.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {n : ℕ}

/-- The local no-boundary case. Choose positive coordinates mapping
onto an open subset of the model space. -/
private theorem local_zero
    (hx : Module.finrank ℝ E = n + 1) (ho : o.RegularOn s) (hm : MeasurableSet s)
    (x : X) (hi : Inside x) (hn : s ∈ 𝓝 x) :
    ∃ u ∈ 𝓝 x, IsOpen u ∧ ∀ (K : Set X) (ω : Form X V n),
      CompactForm s K ω → K ⊆ u → o.integralForm s (exteriorDerivativeWithin ω s) = 0 := by
  -- Choose the chart target.
  have hev := Orientation.regularWithin_iff_frame.mp (ho x (mem_of_mem_nhds hn))
  rw [nhdsWithin_eq_nhds.mpr hn] at hev
  have hf := tendsto_inverseCoord x
  rw [nhdsWithin_eq_nhds.mpr hi] at hf
  obtain ⟨t, ht, hto, htx⟩ := mem_nhds_iff.mp (inter_mem hi (hf (inter_mem hn hev)))
  have htt : t ⊆ leafTarget x := fun _ hz => (ht hz).1
  have hmaps : MapsTo (inverseCoord x) t s := fun _ hz => (ht hz).2.1
  have hinj : InjOn (inverseCoord x) t :=
    (show LeftInvOn (coord x) _ t from fun _ hz => coord_inverseCoord (htt hz)).injOn
  -- Verify positivity.
  have hp : (Orientation.const (o x)).PreservesOrientationOn o (inverseCoord x) t := by
    intro z hz
    have hy := (mapsTo_inverseCoord x (htt hz)).1
    have hd : ((tangentBundle X).frame x (inverseCoord x z)).toContinuousLinearMap =
        diffWithin (inverseCoord x) t z := by
      rw [tangentBundle_frame hy, coe_coordDiff_symm_plain hy, coord_inverseCoord (htt hz),
        diffWithin_of_mem _ (mem_of_superset (hto.mem_nhds hz) htt),
        diffWithin_of_mem _ (hto.mem_nhds hz)]
    rw [← hd]
    exact ⟨((tangentBundle X).frame _ _).bijective, (ht hz).2.2⟩
  -- Transport a form supported in this chart.
  obtain ⟨u, hu, huo, hux⟩ := mem_nhds_iff.mp (inter_mem (chartSource_mem x)
    (continuousAt_coord (mem_of_mem_nhds (chartSource_mem x)) (hto.mem_nhds htx)))
  refine ⟨u, huo.mem_nhds hux, huo, ?_⟩
  intro K ω h hku
  have hks : K ⊆ chartSource x := fun _ hy => (hu (hku hy)).1
  borelize E
  obtain ⟨h', eq⟩ := h.transport hx hx hm (uniqueDiffOnLeaves_of_isOpen hto) hto.measurableSet hp
    ((smoothOn_inverseCoord x).mono htt) hinj hmaps
    ((continuousOn_coord x).mono hks)
    (fun _ hy => (hu (hku hy)).2)
    (fun _ hy => inverseCoord_coord_plain (hks hy))
  exact eq.trans (Orientation.stokes_vec _ hx hto h'.smoothOn h'.compact h'.subset_domain h'.zero_off)

theorem CompactForm.stokes_zero
    {K : Set X} {ω : Form X V n} (h : CompactForm s K ω)
    (hx : Module.finrank ℝ E = n + 1) (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    (hi : ∀ x ∈ K, Inside x ∧ s ∈ 𝓝 x) :
    o.integralForm s (exteriorDerivativeWithin ω s) = 0 := by
  -- Induct from local cases by splitting the form over a union.
  have aux : ∃ u, K ⊆ u ∧ IsOpen u ∧ ∀ (S : Set X) (η : Form X V n),
      CompactForm s S η → S ⊆ u → o.integralForm s (exteriorDerivativeWithin η s) = 0 := by
    refine h.compact.induction_on ?_ ?_ ?_ ?_
    · refine ⟨∅, subset_rfl, isOpen_empty, fun _ _ h he => ?_⟩
      exact o.integralForm_eq_zero hm fun _ hx => h.exteriorDerivative_supp hx fun hz => he hz
    · rintro _ _ h ⟨u, hu, hp⟩
      exact ⟨u, h.trans hu, hp⟩
    · rintro _ _ ⟨u, hu, huo, hup⟩ ⟨v, hv, hvo, hvp⟩
      refine ⟨u ∪ v, union_subset_union hu hv, huo.union hvo, ?_⟩
      intro S η h huv
      obtain ⟨χ, hχ, hχ', h₀, h₁⟩ := cutoff_split (s := s) (u := u)
        (h.compact.isClosed.sdiff hvo) (fun x hx => huo.mem_nhds ((huv hx.1).resolve_right hx.2))
      rw [h.integralForm_split hx ho hs hm hχ, hup _ _ (h.cut hχ) (inter_subset_right.trans h₀),
        zero_add]
      refine hvp _ _ (h.cut hχ') ?_
      intro x hx
      by_contra hn
      exact h₁ hx.2 ⟨hx.1, hn⟩
    · intro x hmem
      obtain ⟨u, hu, hp⟩ := local_zero (V := V) hx ho hm x (hi x hmem).1 (hi x hmem).2
      exact ⟨u, mem_nhdsWithin_of_mem_nhds hu, u, subset_rfl, hp⟩
  obtain ⟨_, hku, _, hp⟩ := aux
  exact hp _ _ h hku

end Yamabe.Manifolds.Stokes

end

end OAI
