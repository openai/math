module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mean value lemmas for locally Lipschitz functions

On a finite-dimensional real vector space, inequalities for directional
derivatives at differentiable points imply segment inequalities by
integration after a generic translation. Likewise a transport PDE at
differentiable points implies actual differentiability along a
characteristic.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Filter MeasureTheory Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


private theorem generic_offset [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] (v : E) (P : E → Prop) (h : ∀ᵐ x ∂μ, P x) :
    Dense {x | ∀ᵐ t : ℝ, P (x + t • v)} := by
  obtain ⟨s, hs, ms, ns⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have ae : ∀ᵐ x ∂μ, x ∈ sᶜ := by rw [ae_iff]; simpa using ns
  have h' : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, x + t • v ∈ sᶜ := by
    rw [Measure.ae_ae_comm]
    · exact Eventually.of_forall fun t =>
        (measurePreserving_add_right μ (t • v)).quasiMeasurePreserving.ae ae
    · exact ms.compl.preimage (show Continuous (fun p : E × ℝ => p.1 + p.2 • v)
        by fun_prop).measurable
  exact Measure.dense_of_ae (h'.mono fun x hx =>
    hx.mono fun _ ht => not_not.mp (fun h => ht (hs h)))

variable {S : Set E} {f g : E → ℝ}

/-- Test the directional inequality just at common differentiability points. -/
theorem segment_bound_aux (hS : IsOpen S) (hf : LocallyLipschitzOn S f)
    (hg : LocallyLipschitzOn S g)
    {v x : E} {a b c : ℝ} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, x + t • v ∈ S)
    (h : ∀ y ∈ S, DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
      c ≤ fderiv ℝ f y v) :
    (b-a)*c ≤ f (x + b • v) - f (x + a • v) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ := Measure.addHaar (G := E)
  have hk : IsCompact ((fun t => x + t • v) '' Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨K, hK, hKi, hKs⟩ := exists_compact_between hk hS (image_subset_iff.mpr hs)
  obtain ⟨_, hF⟩ := (hf.mono hKs).exists_lipschitzOnWith_of_compact hK
  obtain ⟨_, hG⟩ := (hg.mono hKs).exists_lipschitzOnWith_of_compact hK
  have ae : ∀ᵐ y ∂μ, y ∈ interior K →
      DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y := by
    filter_upwards [hF.ae_differentiableWithinAt_of_mem,
      hG.ae_differentiableWithinAt_of_mem] with y hy hy' hyK
    exact ⟨(hy (interior_subset hyK)).differentiableAt (mem_interior_iff_mem_nhds.mp hyK),
      (hy' (interior_subset hyK)).differentiableAt (mem_interior_iff_mem_nhds.mp hyK)⟩
  have hev : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc a b, z + t • v ∈ interior K := by
    obtain ⟨u, w, hu, -, hu', hw', huw⟩ := generalized_tube_lemma
      (s := {x}) isCompact_singleton (t := Icc a b) isCompact_Icc
      (isOpen_interior (s := K) |>.preimage
        (show Continuous (fun p : E × ℝ => p.1 + p.2 • v) by fun_prop))
      (by rintro ⟨_, t⟩ ⟨rfl, ht⟩; exact hKi ⟨t, ht, rfl⟩)
    filter_upwards [hu.mem_nhds (hu' (mem_singleton x))] with z hz t ht
    exact @huw (z,t) ⟨hz,hw' ht⟩
  have cont (t) (ht : t ∈ Icc a b) : ContinuousAt (fun z => f (z + t • v)) x :=
    (hf.continuousOn.continuousAt (hS.mem_nhds (hs t ht))).comp
      (f := fun z => z + t • v) (by fun_prop)
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    ((cont b ⟨hab, le_rfl⟩).sub (cont a ⟨le_rfl, hab⟩))
  apply ((mem_closure_iff_frequently.mp (generic_offset μ v _ ae x)).and_eventually hev).mono
  rintro z ⟨hz, hzK⟩
  let l : ℝ → E := fun t => z + t • v
  have hc : AbsolutelyContinuousOnInterval (f ∘ l) a b := by
    have hl := (LipschitzWith.const z).add (ContinuousLinearMap.toSpanSingleton ℝ v).lipschitzWith
    exact LipschitzOnWith.absolutelyContinuousOnInterval <|
      hF.comp hl.lipschitzOnWith fun t ht => interior_subset (hzK t (uIcc_of_le hab ▸ ht))
  change _ ≤ (f ∘ l) b - (f ∘ l) a
  rw [← hc.integral_deriv_eq_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
    hc.intervalIntegrable_deriv ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  rw [mem_ofPred] at hz
  filter_upwards [hz] with t ht ht'
  have hd : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  obtain ⟨hf', hg'⟩ := ht (hzK _ ht')
  rw [(hf'.hasFDerivAt.comp_hasDerivAt t hd).deriv]
  exact h _ (hKs (interior_subset (hzK _ ht'))) hf' hg'

theorem segment_bound (hS : IsOpen S) (hf : LocallyLipschitzOn S f)
    {v x : E} {a b c : ℝ} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, x + t • v ∈ S)
    (h : ∀ y ∈ S, DifferentiableAt ℝ f y → c ≤ fderiv ℝ f y v) :
    (b-a)*c ≤ f (x + b • v) - f (x + a • v) :=
  segment_bound_aux hS hf hf hab hs (fun y hy hd _ => h y hy hd)

private theorem segment_slope (hS : IsOpen S) (conv : Convex ℝ S) (hf : LocallyLipschitzOn S f)
    {X : ℝ → E} {a b c : ℝ} (hab : a ≠ b) (ha : X a ∈ S) (hb : X b ∈ S)
    (h : ∀ y ∈ S, DifferentiableAt ℝ f y → c ≤ fderiv ℝ f y (slope X a b)) :
    c ≤ slope (f ∘ X) a b := by
  wlog hab' : a < b generalizing a b
  · rw [slope_comm]
    apply this hab.symm hb ha _ (lt_of_le_of_ne (not_lt.mp hab') hab.symm)
    rwa [slope_comm X]
  have h' : ∀ y ∈ S, DifferentiableAt ℝ f y → c * (b-a) ≤ fderiv ℝ f y (X b - X a) := by
    intro y hy hd
    rw [show X b - X a = _ from (sub_smul_slope X a b).symm, map_smul, smul_eq_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (h y hy hd) (sub_nonneg.mpr hab'.le)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab')]
  simpa using segment_bound hS hf zero_le_one (fun t => conv.add_smul_sub_mem ha hb) h'

private theorem slope_eventually (hS : IsOpen S) (hf : LocallyLipschitzOn S f)
    {V : E → E} {r : E → ℝ}
    (h : ∀ y ∈ S, DifferentiableAt ℝ f y → fderiv ℝ f y (V y) = r y)
    {X : ℝ → E} {a : ℝ} (hX : HasDerivAt X (V (X a)) a) (ha : X a ∈ S)
    (hV : ContinuousAt V (X a)) (hr : ContinuousAt r (X a))
    {c : ℝ} (hc : c < r (X a)) :
    ∀ᶠ b in 𝓝[≠] a, c < slope (f ∘ X) a b := by
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  obtain ⟨K, T, hT, hK⟩ := hf ha
  rw [hS.nhdsWithin_eq ha] at hT
  have hev : ∀ᶠ p : E × E in 𝓝 (X a, V (X a)),
      p.1 ∈ S ∧ p.1 ∈ T ∧ d ≤ r p.1 - (K : ℝ) * ‖V p.1 - p.2‖ := by
    apply (continuousAt_fst.eventually (hS.eventually_mem ha)).and
    apply (continuousAt_fst.eventually (eventually_mem_set.mpr hT)).and
    have hc' : ContinuousAt (fun p : E × E => r p.1 - (K:ℝ) * ‖V p.1 - p.2‖)
        (X a, V (X a)) :=
      (hr.comp (f := Prod.fst) (x := (_, _)) continuousAt_fst).sub
        (continuousAt_const.mul (((hV.comp (f := Prod.fst) (x := (_, _))
          continuousAt_fst).sub continuousAt_snd).norm))
    exact hc'.eventually (le_mem_nhds (by simpa using hd'))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  filter_upwards [self_mem_nhdsWithin,
    hX.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hδ),
    hasDerivAt_iff_tendsto_slope.mp hX (Metric.ball_mem_nhds _ hδ)] with b hb hb' hb''
  have hh (y) (hy : y ∈ Metric.ball (X a) δ) :=
    hδ' (y := (y, slope X a b)) (max_lt hy hb'')
  have lip := hK.mono (show Metric.ball (X a) δ ⊆ T from fun y hy => (hh y hy).2.1)
  refine hd.trans_le (segment_slope Metric.isOpen_ball (convex_ball _ δ)
    (hf.mono (fun y hy => (hh y hy).1)) (Ne.symm hb) (Metric.mem_ball_self hδ) hb' ?_)
  intro y hy hdy
  have hd' : d ≤ r y - (K:ℝ) * ‖V y - slope X a b‖ := (hh y hy).2.2
  rw [← h y (hh y hy).1 hdy] at hd'
  have hnorm : ‖fderiv ℝ f y‖ ≤ (K:ℝ) :=
    norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy) lip
  apply hd'.trans
  rw [sub_le_comm, ← map_sub]
  exact (le_abs_self _).trans ((fderiv ℝ f y).le_of_opNorm_le hnorm _)

/-- Differentiate f along a characteristic through x. -/
theorem deriv_along (hS : IsOpen S) (hf : LocallyLipschitzOn S f)
    {V : E → E} {r : E → ℝ}
    (h : ∀ y ∈ S, DifferentiableAt ℝ f y → fderiv ℝ f y (V y) = r y)
    {X : ℝ → E} {a : ℝ} (hX : HasDerivAt X (V (X a)) a) (ha : X a ∈ S)
    (hV : ContinuousAt V (X a)) (hr : ContinuousAt r (X a)) :
    HasDerivAt (f ∘ X) (r (X a)) a := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_order]
  refine ⟨fun _ hc => slope_eventually hS hf h hX ha hV hr hc, fun c hc => ?_⟩
  have h' : ∀ y ∈ S, DifferentiableAt ℝ (-f) y → fderiv ℝ (-f) y (V y) = - r y := by
    intro y hy hd
    rw [fderiv_neg]
    simpa using h y hy (by simpa using hd.neg)
  filter_upwards [slope_eventually hS hf.neg h' hX ha hV hr.neg (neg_lt_neg hc)] with b hb
  apply neg_lt_neg_iff.mp
  rw [← slope_neg]
  exact hb

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
