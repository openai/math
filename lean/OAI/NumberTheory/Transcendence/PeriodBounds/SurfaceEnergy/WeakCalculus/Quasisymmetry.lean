module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.WeakCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.PlanarFan
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Straight seams and quasisymmetry

A continuous, a.e. differentiable real-valued function of locally finite
Dirichlet integral has the integration-by-parts property (`Fine`) if it's
locally Lipschitz off a finite union of lines. The ACL argument here is based on
one-dimensional absolutely continuous FTC and continuity. It avoids a trace
theorem or general capacity machinery.

Another ingredient: quasisymmetric images of lines are null.
Also a limit lemma on a uniformly quasisymmetric family of normalized maps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open scoped ContDiff
open MetricMesh

variable {E F G : Type} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

@[expose] def LipAt (f : E → F) (x : E) : Prop :=
  ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s

lemma lipAt_iff {s : Set E} (hs : IsOpen s) {f : E → F} :
    LocallyLipschitzOn s f ↔ ∀ x ∈ s, LipAt f x := by
  unfold LocallyLipschitzOn LipAt
  apply forall₂_congr; intro x hx; rw [hs.nhdsWithin_eq hx]

lemma LipAt.comp {x : E} {f : E → F} {g : F → G} (hg : LipAt g (f x))
    (hf : LipAt f x) : LipAt (g ∘ f) x := by
  obtain ⟨K, s, hs, h⟩ := hf
  obtain ⟨J, t, ht, j⟩ := hg
  exact ⟨_, _, inter_mem hs (h.continuousOn.continuousAt hs ht),
    j.comp (h.mono inter_subset_left) inter_subset_right⟩

lemma LipAt.congr {f g : E → F} {x : E} (hf : LipAt f x) (hg : g =ᶠ[𝓝 x] f) : LipAt g x := by
  obtain ⟨K, s, hs, h⟩ := hf
  refine ⟨K, _, inter_mem hs hg, fun y hy z hz => ?_⟩
  rw [show g y = _ from hy.2, show g z = _ from hz.2]
  exact h hy.1 hz.1

lemma LipAt.smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ 1 f x) : LipAt f x :=
  hf.exists_lipschitzOnWith

lemma LipAt.mul {f g : E → ℝ} {x : E} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (f * g) x := by
  refine LipAt.comp (f := fun x => (f x, g x)) (g := fun p => p.1 * p.2)
    (.smooth (by fun_prop)) ?_
  obtain ⟨K, s, hs, h⟩ := hf
  obtain ⟨J, t, ht, j⟩ := hg
  exact ⟨_, _, inter_mem hs ht, (h.mono inter_subset_left).prodMk (j.mono inter_subset_right)⟩

variable {u : ℂ → ℝ} {s : Set ℂ}

-- Compare MetricVelocity.Foundations.standard_real; here for plain derivative L², so
-- just immediate from mathlib.
lemma Rough.lip (hs : IsOpen s) (hu : LocallyLipschitzOn s u) : Rough u s := by
  refine .localize fun x hx => ?_
  obtain ⟨K, t, ht, h⟩ := (lipAt_iff hs).mp hu x hx
  obtain ⟨w, sub, hw, hx⟩ := mem_nhds_iff.mp ht
  have g := h.mono sub
  refine ⟨w, hw.mem_nhds hx, build hw g.continuousOn ?_ fun k hk hkw => ?_⟩
  · filter_upwards [g.ae_differentiableWithinAt hw.measurableSet, ae_restrict_mem hw.measurableSet]
      with z hz hzw using hz.differentiableAt (hw.mem_nhds hzw)
  · have : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk.measure_lt_top⟩
    exact MemLp.of_bound (measurable_fderiv ℝ u).aestronglyMeasurable K
      ((ae_restrict_mem hk.measurableSet).mono fun z hz =>
        norm_fderiv_le_of_lipschitzOn ℝ (hw.mem_nhds (hkw hz)) g)

open intervalIntegral

lemma seam_ftc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b))
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc a b → HasDerivAt f (g t) t)
    (hl : {t ∈ uIcc a b | ¬ LipAt f t}.Countable) :
    ∫ t in a..b, g t = f b - f a := by
  let F := fun x => f x - ∫ t in a..x, g t
  have hc : ContinuousOn F (uIcc a b) :=
    hf.sub (continuousOn_primitive_interval' hg left_mem_uIcc)
  -- Residual has countable range; at each good x<max its value also occurs at nearby rationals.
  have hm : (F '' uIcc a b).Countable := by
    refine (((hl.insert (max a b)).image F).union
      (countable_range fun q : ℚ => F (q : ℝ))).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.2.eq_or_lt with ht|ht
    · exact Or.inl ⟨x, Or.inl ht, rfl⟩
    by_cases h : LipAt f x
    swap
    · exact Or.inl ⟨x, Or.inr ⟨hx, h⟩, rfl⟩
    obtain ⟨K, w, hw, lip⟩ := h
    obtain ⟨l, r, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hw (Iio_mem_nhds ht))
    obtain ⟨q, hq, qr⟩ := exists_rat_btwn hr.2
    refine Or.inr ⟨q, ?_⟩
    have sub : uIcc x q ⊆ w := by
      rw [uIcc_of_le hq.le]
      exact fun y hy => (hsub ⟨hr.1.trans_le hy.1, hy.2.trans_lt qr⟩).1
    have sub' := uIcc_subset_uIcc hx
      ⟨hx.1.trans hq.le, (show (q : ℝ) < _ from (hsub ⟨hr.1.trans hq, qr⟩).2).le⟩
    have H := (lip.mono sub).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae
      (hd.mono fun t h ht => (h (sub' (uIoc_subset_uIcc ht))).deriv)] at H
    dsimp only [F]
    rw [← integral_add_adjacent_intervals (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
      (hg.mono_set sub'), H]
    ring
  have h := (hm.mono (intermediate_value_uIcc hc)).measure_zero volume
  simp [uIcc, Real.volume_Icc] at h
  have he := h.1.antisymm h.2
  dsimp only [F] at he
  rw [integral_same, sub_zero] at he
  linear_combination -he

@[expose] def carrier (d : ℂ × ℂ) : Set ℂ :=
  {z | z - d.1 ∈ Submodule.span ℝ {d.2}}

lemma carrier_closed (d : ℂ × ℂ) : IsClosed (carrier d) :=
  (Submodule.closed_of_finiteDimensional _).preimage (continuous_id'.sub continuous_const)

lemma carriers (h : Lines s) : ∃ D : Finset (ℂ × ℂ), s ⊆ ⋃ d ∈ D, carrier d := by
  obtain ⟨D, h⟩ := h
  refine ⟨D, fun z hz => ?_⟩
  obtain ⟨d, hd, t, rfl⟩ := h z hz
  exact mem_biUnion hd (Submodule.mem_span_singleton.mpr ⟨t, by simp⟩)

lemma span_proper (z : ℂ) : Submodule.span ℝ {z} ≠ ⊤ := by
  intro e
  have h := finrank_span_le_card (R := ℝ) {z}
  rw [e] at h
  simp at h

lemma carrier_null (d : ℂ × ℂ) : volume (carrier d) = 0 := by
  unfold carrier
  simp only [sub_eq_add_neg]
  exact (measure_preimage_add_right volume (-d.1) _).trans
    (Measure.addHaar_submodule _ _ (span_proper _))

lemma carriers_null (D : Finset (ℂ × ℂ)) : volume (⋃ d ∈ D, carrier d) = 0 :=
  (measure_biUnion_null_iff D.countable_toSet).mpr fun d _ => carrier_null d

lemma lines_null (h : Lines s) : volume s = 0 := by
  obtain ⟨D, h⟩ := carriers h
  exact measure_mono_null h (carriers_null D)

lemma lines_transverse (h : Lines s) (a : ℂ) :
    ∀ᵐ x ∂volume, ((fun t : ℝ => x + t • a) ⁻¹' s).Countable := by
  obtain ⟨D, sub⟩ := carriers h
  have hae : ∀ᵐ x ∂volume, x ∉ ⋃ d ∈ D, carrier d :=
    compl_mem_ae_iff.mpr (carriers_null D)
  filter_upwards [hae] with x hx
  refine Set.Countable.mono (preimage_mono sub) ?_
  simp_rw [preimage_iUnion]
  refine D.countable_toSet.biUnion fun d hd => Set.Subsingleton.countable ?_
  let p := Submodule.span ℝ {d.2}
  intro t ht u hu
  change x + t • a - d.1 ∈ p at ht
  change x + u • a - d.1 ∈ p at hu
  by_contra hne
  apply hx
  apply mem_biUnion hd
  have ha : a ∈ p := (p.smul_mem_iff (sub_ne_zero.mpr hne)).mp (by
    convert p.sub_mem ht hu using 1
    rw [sub_smul]
    abel)
  change x - d.1 ∈ p
  convert p.sub_mem ht (p.smul_mem t ha) using 1
  abel

-- Averages on unit segments: Fubini to integrate the derivative; FTC along a.e. segment.
lemma stays_lines (hu : Rough u univ) (hk : HasCompactSupport u)
    (hl : Lines {x | ¬ LipAt u x}) : Stays u := by
  refine ⟨hu, hk, fun a => ?_⟩
  let ν := volume.restrict (uIcc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hp : MeasurePreserving (fun p : ℂ × ℝ => p.1 + p.2 • a) (volume.prod ν) volume := by
    have h : MeasurePreserving Prod.swap (volume.prod ν) (ν.prod (volume : Measure ℂ)) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    exact measurePreserving_snd.comp (((MeasurePreserving.id ν).skew_product
      (g := fun t x => x + t • a) (by unfold Function.uncurry; fun_prop)
      (.of_forall fun t => (measurePreserving_add_right _ _).map_eq)).comp h)
  have hd := hu.diff
  rw [Measure.restrict_univ] at hd
  have he := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hd)
  have hi := hp.integrable_comp_of_integrable (hu.integrable_d hk a)
  simp only [Function.comp_def] at hi
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact (hu.integrable_d hk a).1), integral_prod _ hi]
  have hz : (∫ x, u (x + a) - u x) = 0 := by
    rw [integral_sub ((hu.integrable hk).comp_add_right a) (hu.integrable hk),
      integral_add_right_eq_self, sub_self]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [he, hi.prod_right_ae, lines_transverse hl a] with x hd' hi' hl'
  let p : ℝ → ℂ := fun t => x + t • a
  have H : ∫ t in (0 : ℝ)..1, fderiv ℝ u (p t) a = (u ∘ p) 1 - (u ∘ p) 0 := by
    refine seam_ftc (((continuousOn_univ.mp hu.cont).comp (by unfold p; fun_prop)).continuousOn)
      (by rw [intervalIntegrable_iff']; exact hi') ?_ ?_
    · apply (ae_restrict_iff' measurableSet_uIcc).mp
      exact hd'.mono fun t ht => HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt
        (by simpa [p] using (((hasDerivAt_id' t).smul_const a).const_add x))
    · apply hl'.mono
      intro t ht h
      exact ht.2 (LipAt.comp h (.smooth (by unfold p; fun_prop)))
  simpa [p, ν, integral_of_le, integral_Icc_eq_integral_Ioc] using H

/-- Straight seam criterion. -/
lemma Fine.lines (hs : IsOpen s) (hu : Rough u s) (hl : Lines {x ∈ s | ¬ LipAt u x}) :
    Fine u s := by
  refine hu.fine hs fun φ hp => stays_lines (hu.probe hs hp) hp.k.mul_left
    (hl.mono fun x h => ?_)
  change ¬ LipAt (u * φ) x at h
  by_cases hx : x ∈ s
  · exact ⟨hx, fun l => h (l.mul (.smooth hp.c.contDiffAt))⟩
  · have h0 : LipAt (fun _ => (0 : ℝ)) x := .smooth contDiffAt_const
    apply (h _).elim
    refine h0.congr ?_
    filter_upwards [hp.out hx] with y hy
    rw [Pi.mul_apply, hy, Pi.zero_apply, mul_zero]

lemma Fine.lip (hs : IsOpen s) (hu : LocallyLipschitzOn s u) : Fine u s :=
  .lines hs (.lip hs hu) (Lines.empty.mono fun x h => (h.2 ((lipAt_iff hs).mp hu x h.1)).elim)

open Metric

variable {f : ℂ ≃ₜ ℂ} {C α : ℝ}

lemma Quasisym.dist_le (hC : 0 < C) (hα : 0 < α) (hf : Quasisym C α f)
    {x y z : ℂ} (hne : x ≠ y) (hle : dist x y ≤ dist x z) :
    dist (f x) (f y) ≤ C * dist (f x) (f z) := by
  have hp := (dist_pos.mpr hne).trans_le hle
  have hn := dist_pos.mp hp
  refine (div_le_iff₀ (dist_pos.mpr (f.injective.ne hn))).mp
    ((hf _ _ _ hn).trans (mul_le_of_le_one_right hC.le (max_le ?_ ?_)))
  all_goals exact Real.rpow_le_one (by positivity) ((div_le_one hp).mpr hle) (by positivity)

lemma Quasisym.image_carrier_null (hC : 0 < C) (hα : 0 < α) (hf : Quasisym C α f)
    (d : ℂ × ℂ) : volume (f '' carrier d) = 0 := by
  let p := Submodule.span ℝ {d.2}
  have : Nontrivial pᗮ :=
    Submodule.nontrivial_iff_ne_bot.mpr
      (fun h => span_proper _ (p.orthogonal_eq_bot_iff.mp h))
  by_contra hv
  have : NeZero (volume.restrict (f '' carrier d)) :=
    ⟨fun h => hv (Measure.restrict_eq_zero.mp h)⟩
  have hm := (f.isClosedMap _ (carrier_closed d)).measurableSet
  obtain ⟨_, hd, x, hx, rfl⟩ := ((IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    volume (f '' carrier d) (2*C)).and (ae_restrict_mem hm)).exists
  -- density estimate: every small orthogonal displacement v of x produces
  -- a hole in the image set of radius comparable to the distance to f x.
  let w (v : pᗮ) := f (x + v)
  let δ (v : pᗮ) := dist (w v) (f x) / (2*C)
  have he : ∀ᶠ v : pᗮ in 𝓝[≠] 0, x + (v : ℂ) ≠ x :=
    (eventually_mem_nhdsWithin).mono fun v hv h =>
      hv (Subtype.ext (by simpa using h))
  have hδ : Tendsto δ (𝓝[≠] 0) (𝓝[>] 0) := by
    have hc : Continuous δ := by unfold δ w; fun_prop
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, he.mono fun v hv =>
      div_pos (dist_pos.mpr (f.injective.ne hv)) (by positivity)⟩
    rw [← show δ 0 = 0 by simp [δ, w]]
    exact hc.continuousAt.continuousWithinAt
  specialize hd w δ hδ (.of_forall fun v => by
    rw [mem_closedBall, dist_comm]
    simp [δ, mul_div_cancel₀, hC.ne'])
  obtain ⟨v, hpos, hn⟩ := ((hd.eventually (lt_mem_nhds zero_lt_one)).and he).exists
  have hn' := dist_pos.mpr (f.injective.ne hn)
  suffices he : f '' carrier d ∩ closedBall (w v) (δ v) = ∅ by simp [he] at hpos
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
  have he : x - z ∈ p := by simpa using p.sub_mem hx hz
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_real (v.2 (x - z) he)
  have hle : dist (x + (v : ℂ)) x ≤ dist (x + v) z := by
    rw [dist_eq_norm, add_sub_cancel_left, dist_eq_norm, add_sub_right_comm]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq, sq, hp]
    exact le_add_of_nonneg_left (by positivity)
  have h := hf.dist_le hC hα hn hle
  rw [mem_closedBall, dist_comm] at hz'
  have h' := (le_div_iff₀' (by positivity : 0 < 2*C)).mp hz'
  dsimp only [w] at h'
  linarith only [h, h', hn']

lemma Quasisym.image_null (hC : 0 < C) (hα : 0 < α) (hf : Quasisym C α f)
    (hs : Lines s) : volume (f '' s) = 0 := by
  obtain ⟨D, h⟩ := carriers hs
  refine measure_mono_null (image_mono h) ?_
  simp_rw [image_iUnion]
  exact (measure_biUnion_null_iff D.countable_toSet).mpr fun d _ =>
    hf.image_carrier_null hC hα d

structure Ratio (C α : ℝ) (f : ℂ ≃ₜ ℂ) : Prop where
  fwd : Quasisym C α f
  bwd : Quasisym C α f.symm
  zero : f 0 = 0
  one : f 1 = 1

lemma Ratio.symm (h : Ratio C α f) : Ratio C α f.symm :=
  ⟨h.bwd, h.fwd, f.injective (by rw [f.apply_symm_apply, h.zero]),
    f.injective (by rw [f.apply_symm_apply, h.one])⟩

private def modul (C α : ℝ) (r : ℝ) : ℝ := C * max (r ^ α) (r ^ α⁻¹)

variable {ι : Type} {g : ι → ℂ ≃ₜ ℂ}

-- Pointwise limit. Triangle bound using modulus estimate (also in limit).
private lemma limit_aux (l : Ultrafilter ι)
    (hα : 0 < α) (hg : ∀ i, Ratio C α (g i)) :
    ∃ f, TendstoLocallyUniformly (fun i x => g i x) f l := by
  have hp (x : ℂ) : ∃ y, Tendsto (fun i => g i x) (l : Filter ι) (𝓝 y) := by
    have h (i) := (hg i).fwd 0 x 1 zero_ne_one
    simp [(hg _).zero, (hg _).one] at h
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall 0 (modul C α ‖x‖)).ultrafilter_le_nhds'
      (l.map fun i => g i x) (show ∀ᶠ i in (l : Filter ι), _ from
        .of_forall fun i => mem_closedBall.mpr (by rw [dist_zero_right]; exact h i))
    exact ⟨y, hy⟩
  choose f hf using hp
  refine ⟨f, tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_⟩
  let z := x + 1
  have hd : dist x z = 1 := by simp [z, add_comm x]
  have hn : x ≠ z := dist_pos.mp (by rw [hd]; exact one_pos)
  let m y := modul C α (dist x y)
  have hm : Tendsto m (𝓝 x) (𝓝 0) := by
    have hc : Continuous m := by
      unfold m modul
      exact continuous_const.mul (((continuous_const.dist continuous_id').rpow_const
        fun _ => Or.inr hα.le).max
          ((continuous_const.dist continuous_id').rpow_const fun _ => Or.inr (by positivity)))
    rw [← show m x = 0 by simp [m, modul, hα.ne']]
    exact hc.continuousAt
  have bound y i : dist (g i x) (g i y) ≤ m y * dist (g i x) (g i z) :=
    (div_le_iff₀ (dist_pos.mpr ((g i).injective.ne hn))).mp (by
      simpa only [m, modul, hd, div_one] using (hg i).fwd x y z hn)
  have lim y : dist (f x) (f y) ≤ m y * dist (f x) (f z) :=
    le_of_tendsto_of_tendsto' ((hf x).dist (hf y))
      (tendsto_const_nhds.mul ((hf x).dist (hf z))) (bound y)
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun p => m p.2 * dist (f x) (f z) + dist (f x) (g p.1 x) +
      m p.2 * dist (g p.1 x) (g p.1 z))
    (fun p => (dist_triangle4 _ (f x) (g p.1 x) _).trans <| add_le_add
      (add_le_add ((dist_comm _ _).trans_le (lim _)) le_rfl) (bound _ _)) ?_
  have ht : Tendsto (fun p => m p.2) ((l : Filter ι) ×ˢ 𝓝 x) (𝓝 0) := hm.comp tendsto_snd
  simpa only [Function.comp_def, zero_mul, dist_self, add_zero] using
    ((ht.mul_const (dist (f x) (f z))).add
      (tendsto_const_nhds (x := f x) |>.dist ((hf x).comp tendsto_fst))).add
      (ht.mul (((hf x).dist (hf z)).comp tendsto_fst))

private lemma qlimit (l : Ultrafilter ι) (hg : ∀ i, Ratio C α (g i))
    (hp : ∀ x, Tendsto (fun i => g i x) (l : Filter ι) (𝓝 (f x))) : Quasisym C α f :=
  fun x y z hn => le_of_tendsto'
    (((hp x).dist (hp y)).div ((hp x).dist (hp z)) (dist_pos.mpr (f.injective.ne hn)).ne')
    (fun i => (hg i).fwd x y z hn)

lemma Ratio.limit (l : Ultrafilter ι) (hα : 0 < α) (hg : ∀ i, Ratio C α (g i)) :
    ∃ f, Ratio C α f ∧ TendstoLocallyUniformly (fun i x => g i x) (⇑f) l := by
  obtain ⟨a, ha⟩ := limit_aux l hα hg
  obtain ⟨b, hb⟩ := limit_aux l hα (fun i => (hg i).symm)
  have ca := ha.continuous (Eventually.frequently (.of_forall fun i => (g i).continuous))
  have cb := hb.continuous (Eventually.frequently (.of_forall fun i => (g i).symm.continuous))
  have pa x := ha.tendsto_comp ca.continuousAt (tendsto_const_nhds (x := x))
  have pb x := hb.tendsto_comp cb.continuousAt (tendsto_const_nhds (x := x))
  let f : ℂ ≃ₜ ℂ :=
    { toFun := a
      invFun := b
      continuous_toFun := ca
      continuous_invFun := cb
      left_inv x := tendsto_nhds_unique (hb.tendsto_comp cb.continuousAt (pa x))
        (by simp)
      right_inv x := tendsto_nhds_unique (ha.tendsto_comp ca.continuousAt (pb x))
        (by simp) }
  exact ⟨f, ⟨qlimit l hg pa, qlimit l (fun i => (hg i).symm) pb,
    tendsto_nhds_unique (pa 0) (by simp_rw [(hg _).zero]; exact tendsto_const_nhds),
    tendsto_nhds_unique (pa 1) (by simp_rw [(hg _).one]; exact tendsto_const_nhds)⟩, ha⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
