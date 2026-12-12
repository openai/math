module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.RelativeMeasurements
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.CompactMoments
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative
import Mathlib.Probability.CDF

/-!
# Relative measurements

For descending quantiles compare mathlib Probability.Kernel.Representation:
same inverse cdf idea on the unit interval.

Top-fractions give a convenient route from call triangles to
L² continuity of quantiles.

We rely heavily on the existing call geometry (including the
older work directly giving various claims).
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice

universe u

section
open ProbabilityTheory
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma lt_descending_iff (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    s < descending μ t ↔ t < μ.real (Ioi s) := by
  have e x : t < μ.real (Ioi x) ↔ cdf μ x < 1 - t := by
    rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      lt_sub_comm]
  rw [descending, ite_eq_left ht]
  simp_rw [e]
  have hb : BddAbove {x | cdf μ x < 1 - t} := by
    obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually
      (lt_mem_nhds (show 1 - t < 1 by simpa using ht.1))).exists
    exact ⟨x, fun _ hy => le_of_not_ge fun h => (hx.trans_le (monotone_cdf μ h)).not_ge hy.le⟩
  have hn : {x | cdf μ x < 1 - t}.Nonempty :=
    ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds (sub_pos.mpr ht.2))).exists
  rw [lt_csSup_iff hb hn]
  constructor
  · rintro ⟨x,hx,h⟩
    exact (monotone_cdf μ h.le).trans_lt hx
  · intro h
    exact ((((cdf μ).right_continuous s).mono Ioi_subset_Ici_self).eventually
      (gt_mem_nhds h) |>.and self_mem_nhdsWithin).exists

lemma antitone_descending : AntitoneOn (descending μ) (Ioo 0 1) := by
  intro a ha b hb h
  by_contra! e
  rw [lt_descending_iff μ _ hb] at e
  exact lt_irrefl _ ((lt_descending_iff μ _ ha).mpr (h.trans_lt e))

lemma measurable_descending : Measurable (descending μ) := by
  apply measurable_of_restrict_of_restrict_compl
    (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  · exact Antitone.measurable fun a b h => antitone_descending μ a.2 b.2 h
  · convert measurable_const (a := (0:ℝ)) using 1
    funext x
    rw [domRestrict_apply, descending, ite_eq_right x.2]

lemma map_descending : MeasurePreserving (descending μ) bandLeb μ := by
  have m := measurable_descending μ
  have := (Measure.isProbabilityMeasure_map_iff (μ := bandLeb) m.aemeasurable).mpr inferInstance
  refine ⟨m, Measure.ext_of_Iic _ _ fun s => ?_⟩
  have e : descending μ ⁻¹' Ioi s ∩ Ioo 0 1 = Iio (μ.real (Ioi s)) ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
    exact and_congr_left fun ht => lt_descending_iff μ s ht
  rw [← compl_Ioi, measure_compl measurableSet_Ioi, measure_compl measurableSet_Ioi,
    measure_univ, measure_univ, Measure.map_apply m measurableSet_Ioi, bandLeb,
    Measure.restrict_apply (m measurableSet_Ioi), e, Iio_inter_Ioo,
    min_eq_left measureReal_le_one, Real.volume_Ioo, sub_zero, ofReal_measureReal]
  all_goals exact measure_ne_top _ _
end

lemma peak_apply (a : ℝ) (p : Fractions) :
    peak a p = ∫ t in Iio a, p t ∂bandLeb :=
  L2.inner_indicatorConstLp_one (𝕜 := ℝ) _ _ _

lemma peak_integral (p : Fractions) {a : ℝ} (ha : a ∈ Icc 0 1) :
    peak a p = ∫ t in Ioo 0 a, p t := by
  have e : bandLeb.restrict (Iio a) = volume.restrict (Ioo 0 a) := by
    rw [bandLeb, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioo, min_eq_left ha.2]
  rw [peak_apply, e]

lemma peak_zero (p : Fractions) : peak 0 p = 0 := by
  rw [peak_integral p (left_mem_Icc.mpr zero_le_one)]
  simp

lemma peak_one (p : Fractions) : peak 1 p = ∫ t, p t ∂bandLeb :=
  peak_integral p (right_mem_Icc.mpr zero_le_one)

private lemma integral_peak_sub (p : Fractions) {a : ℝ} (ha : a ∈ Icc 0 1) (s : ℝ) :
    (∫ t, (Iio a).indicator (fun t => p t - s) t ∂bandLeb) = peak a p - a * s := by
  rw [integral_indicator measurableSet_Iio,
    integral_sub ((Lp.memLp p).integrable (by norm_num)).integrableOn (integrable_const s),
    setIntegral_const, peak_apply]
  simp [Measure.real, bandLeb, Iio_inter_Ioo, min_eq_left ha.2, ENNReal.toReal_ofReal ha.1]

private lemma peak_sub_le (p : Fractions) {a : ℝ} (ha : a ∈ Icc 0 1) (s : ℝ) :
    peak a p - a * s ≤ ∫ t, (p t - s)⁺ ∂bandLeb := by
  rw [← integral_peak_sub p ha]
  have i := ((Lp.memLp p).integrable (by norm_num)).sub (integrable_const s)
  refine integral_mono (i.indicator measurableSet_Iio) i.pos_part (fun t => ?_)
  by_cases h : t ∈ Iio a
  · rw [indicator_of_mem h]; exact le_posPart _
  · rw [indicator_of_notMem h]; exact posPart_nonneg _

section
variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
  (x y : X)

lemma ae_quantile : quantile x y =ᵐ[bandLeb] descending (relative x y) := by
  have m : MemLp (descending (relative x y)) 2 bandLeb :=
    (memLp_relative x y).comp_measurePreserving (map_descending (relative x y))
  rw [quantile, dite_eq_left m]
  exact m.coeFn_toLp

lemma map_quantile : MeasurePreserving (quantile x y) bandLeb (relative x y) :=
  (map_descending _).congr (Lp.stronglyMeasurable _).measurable (ae_quantile ..).symm

lemma peak_one_quantile : peak 1 (quantile x y) = vol y - vol x := by
  rw [peak_one, ← relative_mean, ← (map_quantile x y).map_eq,
    integral_map (map_quantile x y).measurable.aemeasurable (by fun_prop)]

lemma call_quantile (s : ℝ) :
    call x y s = ∫ t, (quantile x y t - s)⁺ ∂bandLeb := by
  rw [← curve_relative, ← (map_quantile x y).map_eq, curve_map
    (map_quantile x y).measurable.aemeasurable]

private lemma peak_sub_eq {a : ℝ} (ha : a ∈ Icc 0 1) {s : ℝ}
    (l : ∀ t ∈ Ioo (0:ℝ) 1, t < a → s ≤ descending (relative x y) t)
    (r : ∀ t ∈ Ioo (0:ℝ) 1, a ≤ t → descending (relative x y) t ≤ s) :
    peak a (quantile x y) - a * s = call x y s := by
  rw [← integral_peak_sub _ ha, call_quantile]
  have ae : ∀ᵐ t ∂bandLeb, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  refine integral_congr_ae ?_
  filter_upwards [ae_quantile x y, ae] with t e ht
  by_cases h : t ∈ Iio a
  · rw [indicator_of_mem h, e, posPart_eq_self.mpr (sub_nonneg.mpr (l t ht h))]
  · rw [indicator_of_notMem h, e, posPart_eq_zero.mpr
      (sub_nonpos.mpr (r t ht (le_of_not_gt h)))]

lemma peak_min_quantile {a : ℝ} (ha : a ∈ Ioo 0 1) :
    IsLeast (range fun s => a * s + call x y s) (peak a (quantile x y)) := by
  refine ⟨⟨descending (relative x y) a, ?_⟩, ?_⟩
  · simp only
    rw [← peak_sub_eq x y (Ioo_subset_Icc_self ha)]
    · ring
    · exact fun t ht h => antitone_descending _ ht ha h.le
    · exact fun t ht h => antitone_descending _ ha ht h
  · rintro _ ⟨s,rfl⟩
    simp only
    rw [call_quantile, ← sub_le_iff_le_add']
    exact peak_sub_le _ (Ioo_subset_Icc_self ha) s

private lemma norm_fraction (p : Fractions) :
    ‖p‖ ^ 2 = ∫ t, p t ^ 2 ∂bandLeb := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

lemma norm_quantile : ‖quantile x y‖ = dist x y := by
  rw [← sq_eq_sq₀ (norm_nonneg _) dist_nonneg, ← second_relative, norm_fraction,
    ← (map_quantile x y).map_eq,
    integral_map (map_quantile x y).measurable.aemeasurable (by fun_prop)]

private def majors : Set Fractions :=
  {p | (∀ a ∈ Ioo (0:ℝ) 1, peak a (quantile x y) ≤ peak a p) ∧
    peak 1 p = peak 1 (quantile x y)}

omit [MetricSpace X] [Priced X] in
private lemma convex_majors : Convex ℝ (majors x y) := by
  simp only [majors, ofPred_and, ofPred_forall]
  exact (convex_iInter fun a => convex_iInter fun _ =>
    convex_halfSpace_ge (peak a).toLinearMap.isLinear _).inter
    (convex_hyperplane (peak 1).toLinearMap.isLinear _)

private lemma major_convex_order {p : Fractions} (hp : p ∈ majors x y) :
    ConvexOrder (relative x y) (bandLeb.map p) := by
  have m := (Lp.stronglyMeasurable p).measurable.aemeasurable (μ := bandLeb)
  have := (Measure.isProbabilityMeasure_map_iff m).mpr inferInstance
  refine convexOrder_of_mean_curve (integrable_relative ..) ?_ ?_ ?_
  · exact (integrable_map_measure (by fun_prop) m).mpr
      ((Lp.memLp p).integrable (by norm_num))
  · rw [integral_map m (by fun_prop), ← peak_one, hp.2,
      peak_one_quantile, relative_mean]
  intro s
  let a := (relative x y).real (Ioi s)
  have a1 : a ∈ Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [curve_relative, ← peak_sub_eq x y a1, curve_map m]
  · refine le_trans (sub_le_sub_right ?_ _) (peak_sub_le p a1 s)
    rcases a1.1.eq_or_lt with e|e
    · rw [← e, peak_zero, peak_zero]
    rcases a1.2.eq_or_lt with f|f
    · rw [f, hp.2]
    · exact hp.1 _ ⟨e,f⟩
  · exact fun t ht h => ((lt_descending_iff _ s ht).mpr h).le
  · exact fun t ht h => le_of_not_gt fun l => h.not_gt ((lt_descending_iff _ s ht).mp l)

private lemma major_norm {p : Fractions} (hp : p ∈ majors x y) :
    ‖quantile x y‖ ≤ ‖p‖ := by
  have m := (Lp.stronglyMeasurable p).measurable.aemeasurable (μ := bandLeb)
  have i : Integrable (· ^ 2) (bandLeb.map p) :=
    (integrable_map_measure (by fun_prop) m).mpr (Lp.memLp p).integrable_sq
  have h := (major_convex_order x y hp _ even_two.convexOn_pow i).2
  rw [second_relative, integral_map m (by fun_prop), ← norm_fraction,
    ← norm_quantile] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- The quantile is the projection of zero to the convex set of majorizers. -/
lemma majorize (p : Fractions)
    (h : ∀ a ∈ Ioo (0:ℝ) 1, peak a (quantile x y) ≤ peak a p)
    (h1 : peak 1 (quantile x y) = peak 1 p) :
    ‖quantile x y‖ ^ 2 ≤ ⟪quantile x y, p⟫ := by
  have q : quantile x y ∈ majors x y := ⟨fun _ _ => le_rfl, rfl⟩
  let least : IsLeast (range fun w : majors x y => ‖(w : Fractions)‖) ‖quantile x y‖ :=
    ⟨⟨⟨_,q⟩,rfl⟩, by rintro _ ⟨⟨w,hw⟩,rfl⟩; exact major_norm _ _ hw⟩
  simpa [inner_sub_right, real_inner_self_eq_norm_sq] using
    (norm_eq_iInf_iff_real_inner_le_zero (u := 0) (convex_majors x y) q).mp
      (by simpa [iInf] using least.csInf_eq.symm) p ⟨h,h1.symm⟩

lemma peak_triangle (z : X) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    peak a (quantile x z) ≤ peak a (quantile x y) + peak a (quantile y z) := by
  obtain ⟨s,hs⟩ := (peak_min_quantile x y ha).1
  obtain ⟨t,ht⟩ := (peak_min_quantile y z ha).1
  rw [← hs, ← ht]
  refine le_trans ((peak_min_quantile x z ha).2 (mem_range_self (s+t))) ?_
  simp only [mul_add]
  linarith only [call_triangle x y z s t]

private lemma peak_bound (z w : X) :
    ‖quantile x y‖ ^ 2 ≤ ⟪quantile x y, quantile z w⟫ +
        dist x y * (dist x z + dist y w) := by
  let p := quantile x z + quantile w y
  have hp : ‖p‖ ≤ dist x z + dist y w := by
    simpa [norm_quantile, dist_comm w y] using norm_add_le (quantile x z) (quantile w y)
  refine le_trans (majorize x y (quantile z w + p) ?_ ?_) ?_
  · intro a ha
    simp only [p, map_add]
    linarith only [peak_triangle x z w ha, peak_triangle x w y ha]
  · simp only [p, map_add, peak_one_quantile]
    ring
  · rw [inner_add_right, ← norm_quantile]
    gcongr
    exact (real_inner_le_norm ..).trans (by gcongr)

lemma dist_quantile_le (z w : X) :
    dist (quantile x y) (quantile z w) ≤
      √((dist x y + dist z w) * (dist x z + dist y w)) := by
  apply Real.le_sqrt_of_sq_le
  rw [dist_eq_norm, norm_sub_sq_real]
  have h := peak_bound z w x y
  rw [real_inner_comm, dist_comm z x, dist_comm w y] at h
  linarith only [h, peak_bound x y z w]

lemma continuous_quantile :
    Continuous (fun p : X × X => quantile p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun q => dist_quantile_le q.1 q.2 p.1 p.2) ?_)
  have c : Continuous (fun q : X × X =>
      √((dist q.1 q.2 + dist p.1 p.2) * (dist q.1 p.1 + dist q.2 p.2))) := by fun_prop
  simpa using c.tendsto p

theorem quantileReader : QuantileReader X where
  repr := ae_quantile
  order _ _ := antitone_descending _
  map _ _ := map_descending _
  norm := norm_quantile
  continuous := continuous_quantile
  integral := peak_integral
  peak_min := peak_min_quantile
  peak_inf x y _ h := (peak_min_quantile x y h).csInf_eq.symm
  peak_one := peak_one_quantile
  majorize := majorize

end

section
variable {Y : Type*} [MeasurableSpace Y]

lemma wasserstein_le [PseudoMetricSpace Y] {μ ν : Measure Y} (ρ : Measure (Y × Y))
    (hμ : ρ.map Prod.fst = μ) (hν : ρ.map Prod.snd = ν) :
    wasserstein μ ν ≤ (∫⁻ p, edist p.1 p.2 ^ 2 ∂ρ) ^ (1/2 : ℝ) :=
  iInf_le_of_le ρ (iInf_le_of_le hμ (iInf_le _ hν))

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}

lemma wasserstein_le_of_map [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] {μ ν : Measure Y} {f g : D → Y}
    (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν) :
    wasserstein μ ν ≤ (∫⁻ t, edist (f t) (g t) ^ 2 ∂ρ) ^ (1/2 : ℝ) := by
  have m := hf.measurable.prodMk hg.measurable
  refine (wasserstein_le (ρ.map (fun t => (f t,g t)))
    ((Measure.map_map measurable_fst m).trans hf.map_eq)
    ((Measure.map_map measurable_snd m).trans hg.map_eq)).trans ?_
  rw [lintegral_map (by fun_prop) m]

lemma wasserstein_le_edist [NormedAddCommGroup Y] [SecondCountableTopology Y]
    [BorelSpace Y] {μ ν : Measure Y} {f g : Lp Y 2 ρ}
    (hf : MeasurePreserving f ρ μ) (hg : MeasurePreserving g ρ ν) :
    wasserstein μ ν ≤ edist f g := by
  refine (wasserstein_le_of_map hf hg).trans ?_
  rw [Lp.edist_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
  · simp [edist_eq_enorm_sub, ENNReal.rpow_ofNat]
  · exact (hf.measurable.sub hg.measurable).aestronglyMeasurable

end

section
variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]

lemma tendsto_wasserstein (x y : X) :
    Tendsto (fun p : X × X => wasserstein (relative p.1 p.2) (relative x y))
      (𝓝 (x,y)) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.mp (continuous_quantile.tendsto (x,y)))
    (fun _ => bot_le) (fun _ => wasserstein_le_edist (map_quantile ..) (map_quantile ..))

lemma continuous_relativeP : Continuous (fun p : X × X => relativeP p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine weak_of_curve (A := dist p.1 p.2 ^ 2 + 1) (integrable_relative ..) ?_ ?_
  · filter_upwards [((continuous_fst.dist continuous_snd).pow 2).continuousAt (x := p)
      |>.eventually (ge_mem_nhds (lt_add_one _))] with q h
    exact ⟨integrable_sq_relative .., (second_relative ..).trans_le h⟩
  · intro s
    change Tendsto (fun q : X × X => curve (relative q.1 q.2) s) _
      (𝓝 (curve (relative p.1 p.2) s))
    simp_rw [curve_relative]
    exact (show Continuous (fun q : X × X => call q.1 q.2 s) by fun_prop).tendsto p

lemma unique_relative (x y : X) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (e : curve μ = call x y) : μ = relative x y := by
  refine curve_inj_of_integrable (fun s => ?_)
    (integrable_excess (integrable_relative x y)) (by rw [curve_relative, e])
  obtain ⟨t,ht⟩ := exists_lt (min s (vol y - vol x))
  rw [lt_min_iff] at ht
  have pos : 0 < curve μ t := by
    rw [e]
    have q := call_reflect x y t
    rw [vol_shift] at q
    linarith only [ht, q, call_nonneg y x (-t)]
  have i : Integrable (fun z => (z-t)⁺) μ :=
    of_not_not fun h => pos.ne' (integral_undef h)
  refine i.mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
  exact max_le_max (sub_le_sub_left ht.1.le z) le_rfl

theorem callReader : CallReader X where
  formula x y s := by rw [call_eq_gap, gap, sup_comm]
  zero := call_zero
  shift_example x t s := by rw [call_shift_right, call_self, neg_sub]; rfl
  convex := convex_call
  diff x y a ha := by
    have e s : call x y s - call x y (s+a) =
        vol (shift x s ⊔ y) - vol (shift x s ⊔ shift y (-a)) := by
      rw [← sub_neg_eq_add, ← call_shift_right, call, call, gap, gap,
        sub_sub_sub_cancel_right, sup_comm y, sup_comm (shift y _)]
    refine ⟨e, fun s => ⟨sub_nonneg.mpr (call_anti _ _ (le_add_of_nonneg_right ha)), ?_⟩, ?_⟩
    · simpa using call_sub_le x y (show s ≤ s+a from le_add_of_nonneg_right ha)
    · have d s : call x y s - call x y (s+a) = gap y (shift x s ⊔ shift y (-a)) := by
        rw [e, gap, sup_left_comm y,
          sup_eq_left.mpr (shift_le y (neg_nonpos.mpr ha))]
      simp_rw [d]
      exact fun _ _ h => gap_anti_right _ (sup_le_sup (shift_mono_right x h) le_rfl)
  reflect x y s := by rw [call_reflect, vol_shift]; ring
  tails {x y} _ h s := by
    refine ⟨fun e => call_eq_zero.mpr (h.mono e).2, fun e => ?_⟩
    have q := call_reflect x y s
    rw [call_eq_zero.mpr (h.mono (le_neg.mpr e)).1, vol_shift] at q
    linarith only [q]
  prob _ _ := inferInstance
  memLp := memLp_relative
  moments _ _ := ⟨integrable_relative .., integrable_sq_relative ..,
    relative_mean .., second_relative ..⟩
  integrable_calls x y := integrable_excess (integrable_relative x y)
  law := curve_relative
  unique := unique_relative
  deriv := call_hasDerivWithinAt
  reverse := relative_neg
  scaled x y _ h := ⟨relativeScaled_map .., curve_relativeScaled x y h⟩
  -- same integrability step as in Relative.second (private)
  tailRMS x y s := ⟨(second_excess (integrable_relative x y)
    (by rw [curve_relative]; exact integrable_call_Ioi x y s)).1, second_right ..⟩
  weak := continuous_relativeP
  quadratic := tendsto_wasserstein
  joint := dist_sup_inf_le

private lemma ess_le (x y : X) (a : ℝ≥0) :
    essSup (fun z => ENNReal.ofReal |z|) (relative x y) ≤ a ↔ Strip x y a := by
  rw [← relative_abs_iff]
  simp_rw [← ENNReal.ofReal_le_coe]
  refine ⟨fun h => ?_, fun h => essSup_le_of_ae_le _ h⟩
  filter_upwards [ae_le_essSup (μ := relative x y) (f := fun z => ENNReal.ofReal |z|)] with z hz
  exact hz.trans h

lemma tightGap_eq (x y : X) :
    tightGap x y = essSup (fun z => ENNReal.ofReal |z|) (relative x y) := by
  refine le_antisymm ?_ (le_iInf fun a => le_iInf fun ha => (ess_le x y a).mpr ha)
  cases e : essSup (fun z => ENNReal.ofReal |z|) (relative x y) with
  | top => exact le_top
  | coe a => exact iInf_le_of_le a (iInf_le _ ((ess_le x y a).mp e.le))

lemma tightGap_le (x y : X) (a : ℝ≥0) : tightGap x y ≤ a ↔ Strip x y a := by
  rw [tightGap_eq, ess_le]

theorem radiiReader : RadiiReader X where
  bound _ _ _ := by rw [shift_neg_le_iff, and_comm]; rfl
  both hx hy := hx.trans hy.symm
  support _ _ _ := relative_abs_iff
  essential := tightGap_eq
  toll := tightGap_le
  symmetry x y := by simp [tightGap, Strip, and_comm]
  separation x y := by simpa using tightGap_le x y 0
  triangle x y z := by
    cases e : tightGap x y with
    | top => simp
    | coe a =>
      cases f : tightGap y z with
      | top => simp
      | coe b =>
        rw [← ENNReal.coe_add, tightGap_le]
        exact ((tightGap_le x y a).mp e.le).trans ((tightGap_le y z b).mp f.le)
  abs_value := relative_abs
  first _ _ := by rw [relative_abs]; exact gap_add_gap_le_dist ..
  second hx hy := by rw [relative_abs, two_mul]; exact (hx.trans hy.symm).dist_sq_le
  order := by
    have : TopologicalLattice X := topologicalLattice
    -- as Supply.Trade
    simp only [← sup_eq_right]
    exact isClosed_eq continuous_sup continuous_snd
  order_call _ _ := by simp
  calls := by fun_prop
  joins := lipschitz_sup.continuous
  meets := lipschitz_inf.continuous
  gap_positive := gap_nonneg
  gap_joint := gap_sup_add_gap_inf
  grows := tendsto_clip
  clipped x o _ := clip_strip x o
  clipping {x o r} hx := by
    have t := (show Continuous (fun y => clip y o r) by fun_prop).tendsto x
    rw [hx.clip_eq] at t
    exact ⟨t, by simpa using tendsto_id.dist t⟩
  clip_RMS x o _ h := second_clip o x h

end

theorem lawClaim : LawClaim.{u} :=
  fun _ _ _ _ _ => ⟨callReader, radiiReader, quantileReader⟩

/-! ## Changing units along a limit -/

section
variable {ι : Type*} {u : Filter ι} [u.NeBot]

private lemma weak_second {μ : ProbabilityMeasure ℝ} {m : ι → ProbabilityMeasure ℝ}
    {A : ℝ} (l : Tendsto m u (𝓝 μ))
    (h : ∀ᶠ i in u, HasCost (· ^ 2) (m i) A)
    (tails : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ ∀ᶠ i in u,
      (∫ z in {z | t ≤ |z|}, z^2 ∂(m i : Measure ℝ)) < ε) :
    Tendsto (fun i => ∫ z : ℝ, z^2 ∂(m i)) u (𝓝 (∫ z : ℝ, z^2 ∂μ)) := by
  have sq : Continuous (fun z : ℝ => z ^ 2) := by fun_prop
  have r := HasCost.limit sq sq_nonneg l tendsto_const_nhds h
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have g : ¬HasCost (· ^ 2) μ a := fun s => ha.not_ge s.2
    have e := (l.prodMk_nhds tendsto_const_nhds).eventually
      ((closed_hasCost sq sq_nonneg).isOpen_compl.mem_nhds g)
    filter_upwards [e,h] with i e hi
    exact lt_of_not_ge (fun b => e ⟨hi.1,b⟩)
  · obtain ⟨b,hb,ba⟩ := exists_between ha
    obtain ⟨t,t0,ht⟩ := tails _ (sub_pos.mpr ba)
    let f z := min (z ^ 2) (t ^ 2)
    have c : Continuous f := sq.min continuous_const
    have f0 z : 0 ≤ f z := le_min (sq_nonneg _) (sq_nonneg _)
    have bnd (z) : ‖f z‖ ≤ z ^ 2 := by
      rw [Real.norm_of_nonneg (f0 _)]
      exact min_le_left ..
    have hlt : (∫ z, f z ∂μ) < b :=
      (integral_mono (r.1.mono' c.aestronglyMeasurable (.of_forall bnd)) r.1
        (fun _ => min_le_left ..)).trans_lt hb
    have k := tendsto_integral_of_subcost sq sq_nonneg l tendsto_const_nhds h c
      (fun a _ => ⟨t ^ 2, fun z => by
        rw [abs_of_nonneg (f0 _)]
        exact (min_le_right ..).trans (le_add_of_nonneg_left (by positivity))⟩)
    filter_upwards [ht,h,k.eventually (gt_mem_nhds hlt)] with i et hi eb
    have si := hi.1
    have fi := si.mono' c.aestronglyMeasurable (.of_forall bnd)
    have d : MeasurableSet {z | t ≤ |z|} := measurableSet_le (by fun_prop) (by fun_prop)
    rw [← integral_indicator d] at et
    apply lt_of_le_of_lt _ (lt_of_lt_of_eq (add_lt_add et eb) (sub_add_cancel _ _))
    rw [← integral_add (si.indicator d) fi]
    refine integral_mono si ((si.indicator d).add fi) fun z => ?_
    simp only
    by_cases hz : z ∈ {z | t ≤ |z|}
    · rw [indicator_of_mem hz]
      exact le_add_of_nonneg_right (f0 z)
    · rw [indicator_of_notMem hz, zero_add]
      have : |z| ≤ t := le_of_not_ge hz
      exact le_min le_rfl ((sq_le_sq.mpr (this.trans (le_abs_self _))))
end

section
variable {ι : Type*} {X : ι → Type*}
  [∀ i, Lattice (X i)] [∀ i, Book (X i)] [∀ i, MetricSpace (X i)] [∀ i, Priced (X i)]
  {u : Ultrafilter ι} {x y : ∀ i, X i} {R : ι → ℝ} {A : ℝ}
  (hR : ∀ᶠ i in u, 0 < R i) (h : ∀ᶠ i in u, dist (x i) (y i) / R i ≤ A)
include hR h

private lemma scaled_cost : ∀ᶠ i in u,
    HasCost (· ^ 2) (relativeScaled (x i) (y i) (R i)) (A ^ 2) := by
  filter_upwards [hR,h] with i r b
  refine ⟨(memLp_relativeScaled ..).integrable_sq, ?_⟩
  rw [second_relativeScaled]
  gcongr

lemma tendsto_lawCut :
    Tendsto (fun i => relativeScaled (x i) (y i) (R i)) u (𝓝 (lawCut u x y R)) := by
  obtain ⟨μ,-,l⟩ := (compact_second _).ultrafilter_le_nhds' (u.map _)
    (scaled_cost hR h)
  refine tendsto_nhds_limUnder ⟨μ,l⟩

lemma integrable_sq_lawCut :
    Integrable (· ^ 2) (lawCut u x y R : Measure ℝ) :=
  (HasCost.limit (by fun_prop) sq_nonneg (tendsto_lawCut hR h) tendsto_const_nhds
    (scaled_cost hR h)).1

lemma tendsto_curve_lawCut (s : ℝ) :
    Tendsto (fun i => call (x i) (y i) (s * R i) / R i) u
      (𝓝 (curve (lawCut u x y R) s)) :=
  (tendsto_curve_second (tendsto_lawCut hR h) (scaled_cost hR h) s).congr'
    (hR.mono fun _ r => curve_relativeScaled _ _ r s)

lemma lawCut_neg :
    (lawCut u x y R : Measure ℝ).map Neg.neg = lawCut u y x R := by
  have e : (lawCut u x y R).map Neg.neg = lawCut u y x R := by
    have t := ((ProbabilityMeasure.continuous_map continuous_neg).tendsto _).comp
      (tendsto_lawCut hR h)
    refine tendsto_nhds_unique t ((tendsto_lawCut (A := A) hR (h.mono fun _ hi => by
      rwa [dist_comm])).congr ?_)
    intro i
    exact Subtype.ext (relativeScaled_neg ..).symm
  exact congrArg Subtype.val e

/-- If there is no macroscopic scaled quadratic tail,
there is no escape of distance in the law ultralimit. -/
lemma tendsto_rms_lawCut
    (tails : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ ∀ᶠ i in u,
      tail (x i) (y i) (t * R i) / R i ≤ ε ∧ tail (y i) (x i) (t * R i) / R i ≤ ε) :
    Tendsto (fun i => dist (x i) (y i) / R i) u
      (𝓝 (√(∫ z, z^2 ∂(lawCut u x y R : Measure ℝ)))) := by
  refine (weak_second (tendsto_lawCut hR h) (scaled_cost hR h) ?_).sqrt.congr' ?_
  · intro ε hε
    let s := √(ε/10)
    obtain ⟨t,ht,e⟩ := tails s (by unfold s; positivity)
    refine ⟨2*t, by positivity, ?_⟩
    filter_upwards [e,hR] with i ei ri
    refine (scaled_tail_bound (x i) (y i) ri ht).trans_lt
      (lt_of_le_of_lt (b := 4 * (s^2 + s^2)) ?_ ?_)
    · obtain ⟨ei,ei'⟩ := ei
      gcongr <;> exact div_nonneg (tail_nonneg ..) ri.le
    · rw [Real.sq_sqrt (by positivity)]
      linarith
  · filter_upwards [hR] with i ri
    rw [second_relativeScaled, Real.sqrt_sq (by positivity)]
end

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
