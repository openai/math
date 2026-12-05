module

public import OAI.Yamabe.Manifolds.Density.Reference
public import OAI.Yamabe.Manifolds.Density.UnitFrame
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace OAI

/-! Density integration and change of variables.

All main results concern top-degree densities (dimension hypotheses `hx`, `hy`).
Change of variables requires a smooth injective map on a UniqueDiffOnLeaves measurable set;
`_subset` variants allow computing the derivative on a larger set, with UniqueDiffOnLeaves and
smoothness there, injectivity and measurability needed only on the smaller set. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

universe u v u' v'

venues.{u,v} X E (n := 1)

venues.{u',v'} Y F (n := 1)

variable {n : ℕ}

local notation:arg "D" n:arg => Fin n → ℝ

namespace Density

variable {s t : Set X} {d d' : Density X n ℝ} {b : Density Y n ℝ} {f : X → Y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Density X n V} {σ : Density Y n V}

/-! ## Volume of a good density -/

section

variable (hx : Module.finrank ℝ E = n)
include hx

lemma RegularOn.cov_ref (hd : d.RegularOn s) (hm : MeasurableSet s)
    (hp : ∀ x ∈ s, ∀ e, 0 ≤ d x e) :
    ChangeOfVariables (referenceMeasure X n) d.volume id s (d.ratio (referenceDensity X n)) := by
  have h := (ref_goodPosOn X n).mono (subset_univ s)
  rw [volume]
  exact ChangeOfVariables.id_withDensity _ hm (hd.continuousOn_ratio hx h).domRestrict.measurable
    fun x hx' => mul_nonneg (inv_nonneg.mpr (h.nonneg hx hx' _)) (hp x hx' _)

lemma RegularPositiveOn.cov_ref (hd : d.RegularPositiveOn s) (hm : MeasurableSet s) :
    ChangeOfVariables (referenceMeasure X n) d.volume id s (d.ratio (referenceDensity X n)) :=
  hd.toRegularOn.cov_ref hx hm fun _ => hd.nonneg hx

lemma cov_ratio (hd : d.RegularPositiveOn s) (hd' : d'.RegularOn s)
    (hm : MeasurableSet s) (hp : ∀ x ∈ s, ∀ e, 0 ≤ d' x e) :
    ChangeOfVariables d.volume d'.volume id s (d'.ratio d) :=
  (hd.cov_ref hx hm).of_comp (by rw [image_id]) (.subtype_coe hm)
    (hd'.continuousOn_ratio hx hd).domRestrict.measurable
    (fun _ hx' => mul_nonneg (inv_nonneg.mpr (hd.nonneg hx hx' _)) (hp _ hx' _))
    ((hd'.cov_ref hx hm hp).congr_weight fun _ hx' => (hd.positiveOn.ratio_smul hx hx' _ _).symm)

lemma RegularPositiveOn.volume_null_iff (hd : d.RegularPositiveOn s) (hm : MeasurableSet s)
    (ht : t ⊆ s) :
    d.volume t = 0 ↔ referenceMeasure X n t = 0 := by
  simpa only [image_id] using (hd.cov_ref hx hm).image_null_iff
    (fun _ hx' => hd.positiveOn.ratio_pos hx (ref_goodPosOn X n).positiveOn hx' (mem_univ _)) ht

lemma RegularPositiveOn.volume_pos_of_mem_nhds (hd : d.RegularPositiveOn s)
    {x : X} (hs : s ∈ 𝓝 x) : 0 < d.volume s := by
  have := ref_isOpenPosMeasure X hx
  refine lt_of_lt_of_le ?_ (measure_mono interior_subset)
  rw [pos_iff_ne_zero, Ne, (hd.mono interior_subset).volume_null_iff hx
    isOpen_interior.measurableSet Subset.rfl]
  exact isOpen_interior.measure_ne_zero _ ⟨x, mem_interior_iff_mem_nhds.mpr hs⟩

lemma RegularPositiveOn.isOpenPosMeasure (hd : d.RegularPositiveOn univ) :
    d.volume.IsOpenPosMeasure :=
  ⟨fun t ht ⟨_,hx'⟩ =>
    ((hd.mono (subset_univ t)).volume_pos_of_mem_nhds hx (ht.mem_nhds hx')).ne'⟩

lemma RegularPositiveOn.integral_eq (hd : d.RegularPositiveOn s) (hm : MeasurableSet s)
    (ρ : Density X n V) :
    ρ.integral s = ∫ x in s, ρ.ratio d x ∂d.volume := by
  have he := (hd.cov_ref hx hm).integral_image (ρ.ratio d)
  rw [image_id] at he
  rw [he]
  exact setIntegral_congr_fun hm fun _ hx' => (hd.positiveOn.ratio_smul hx hx' _ _).symm

lemma RegularPositiveOn.integrable_iff (hd : d.RegularPositiveOn s) (hm : MeasurableSet s) :
    ρ.Integrable s ↔ IntegrableOn (ρ.ratio d) s d.volume := by
  have he := (hd.cov_ref hx hm).integrableOn_image (ρ.ratio d)
  rw [image_id] at he
  rw [he]
  exact (integrableOn_congr_fun (fun _ hx' => hd.positiveOn.ratio_smul hx hx' _ _) hm).symm

lemma RegularOn.integrable_compact (h : ρ.RegularOn s) (hs : IsCompact s) :
    ρ.Integrable s := by
  have := ref_isLocallyFiniteMeasure X hx
  exact (h.continuousOn_ratio hx ((ref_goodPosOn X n).mono
    (subset_univ _))).integrableOn_compact hs

lemma RegularOn.integrable (h : ρ.RegularOn s) (hm : MeasurableSet s)
    {K : Set X} (hK : IsCompact K) (hs : K ⊆ s) (hz : EqOn ρ 0 (s \ K)) :
    ρ.Integrable s := by
  have hi : ρ.Integrable (s \ K) := integrable_zero.congr (hm.diff hK.measurableSet) hz.symm
  rw [←sdiff_union_of_subset hs]
  exact IntegrableOn.union hi ((h.mono hs).integrable_compact hx hK)

lemma RegularOn.volume_lt_top (hd : d.RegularOn s) (hs : IsCompact s) : d.volume s < ∞ := by
  rw [volume, withDensity_apply _ hs.measurableSet]
  exact MeasureTheory.Integrable.lintegral_lt_top (hd.integrable_compact hx hs)

lemma RegularOn.isLocallyFiniteMeasure (hd : d.RegularOn univ) : IsLocallyFiniteMeasure d.volume := by
  refine ⟨fun x => ?_⟩
  obtain ⟨K,hK,hn⟩ := exists_compact_mem_nhds x
  exact ⟨K,hn,(hd.mono (subset_univ _)).volume_lt_top hx hK⟩

end

/-! ## Change of variables -/

section

variable (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
  (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
  (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t)
include hx hy hs hf ht hm hi

lemma cov_ref_subset :
    ChangeOfVariables (referenceMeasure X n) (referenceMeasure Y n) f t (((referenceDensity Y n).pullWithin f s).ratio (referenceDensity X n)) := by
  have := vol_polishSpace X
  have hd := ref_goodPosOn X n
  have hb := ref_goodPosOn Y n
  let d := (referenceDensity Y n).pullWithin f s
  have hg := hb.toRegularOn.pullWithin hy hs hf (mapsTo_univ ..)
  let w := d.ratio (referenceDensity X n)
  have wc : ContinuousOn w s := hg.continuousOn_ratio hx (hd.mono (subset_univ _))
  have wp (x) : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr (hd.nonneg hx (mem_univ _) _))
    (hb.nonneg hy (mem_univ _) _)
  change ChangeOfVariables _ _ _ _ w
  refine ChangeOfVariables.glue hm ((hf.continuousOn.mono ht).measurableEmbedding hm hi)
    (wc.mono ht).domRestrict.measurable (fun x _ => wp x) fun x hx' => ?_
  obtain ⟨p,c,q,hp,hx''⟩ := exists_plaque hx x
  refine ⟨t ∩ p '' c, inter_subset_left, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hp.isOpen.mem_nhds hx'')), ?_⟩
  let a := p ⁻¹' s ∩ c
  let b := p ⁻¹' t ∩ c
  have ua := hp.uniqueDiffOnLeaves_preimage hs
  have pa : SmoothOn 1 p a := hp.smoothOn.mono inter_subset_right
  have ba : b ⊆ a := inter_subset_inter (preimage_mono ht) Subset.rfl
  have mb := ((refVolume X hx).cov_plaque hp).measurableSet_preimage hm
  have ib : InjOn p b := hp.injOn.mono inter_subset_right
  have cp := (reference X hx).cov_subset (refVolume X hx) ua pa ba mb ib
  have sub : t ∩ p '' c ⊆ s := inter_subset_left.trans ht
  refine cp.of_comp (image_preimage_inter ..)
    ((hf.continuousOn.mono sub).measurableEmbedding (hm.inter hp.isOpen.measurableSet)
      (hi.mono inter_subset_left))
    (wc.mono sub).domRestrict.measurable (fun y _ => wp y) ?_
  have mp : MapsTo p a s := fun _ hz => hz.1
  refine ((reference Y hy).cov_subset (refVolume Y hy) ua (hf.comp pa mp) ba mb
    (hi.comp ib (fun _ hz => hz.1))).congr_weight (fun z hz => ?_)
  have hz' := ba hz
  rw [jacobian, diffWithin_comp hz' ua (hf _ (mp hz')) (pa z hz') mp]
  exact (hd.smul_ratio hx (mem_univ _) (hg.equivariant _ (mp hz')) _).symm

lemma integral_pullWithin_subset (h : σ.EquivariantOn (f '' t)) :
    (σ.pullWithin f s).integral t = σ.integral (f '' t) := by
  rw [integral, integral, (cov_ref_subset hx hy hs hf ht hm hi).integral_image]
  exact setIntegral_congr_fun hm fun x hx' =>
    (ref_goodPosOn Y n).ratio_pullWithin hy (mem_univ _) (h _ (mem_image_of_mem _ hx')) _ _

lemma integrable_pullWithin_subset (h : σ.EquivariantOn (f '' t)) :
    (σ.pullWithin f s).Integrable t ↔ σ.Integrable (f '' t) := by
  rw [Integrable, Integrable, (cov_ref_subset hx hy hs hf ht hm hi).integrableOn_image]
  exact integrableOn_congr_fun (fun x hx' =>
    (ref_goodPosOn Y n).ratio_pullWithin hy (mem_univ _) (h _ (mem_image_of_mem _ hx')) _ _) hm

lemma cov_of_eq_pullWithin_subset (hb : b.EquivariantOn (f '' t)) (he : EqOn d (b.pullWithin f s) t) :
    ChangeOfVariables d.volume b.volume f t (fun _ => 1) := by
  have h := cov_ref_subset hx hy hs hf ht hm hi
  refine ⟨hm, h.embedding, measurable_const, fun _ _ => zero_le_one, fun u hu mu => ?_⟩
  simp only [ENNReal.ofReal_one, setLIntegral_one]
  rw [volume, volume, withDensity_apply _ (h.mono hu mu).measurableSet_image,
    withDensity_apply _ mu, (h.mono hu mu).lintegral_image]
  refine setLIntegral_congr_fun mu fun x hx' => ?_
  rw [ratio_congr (he (hu hx')) rfl, (ref_goodPosOn Y n).ratio_pullWithin hy (mem_univ _)
    (hb _ (mem_image_of_mem _ (hu hx'))), smul_eq_mul, ENNReal.ofReal_mul (h.nonneg x (hu hx'))]

lemma cov_pullWithin_subset (hb : b.EquivariantOn (f '' t)) :
    ChangeOfVariables (b.pullWithin f s).volume b.volume f t (fun _ => 1) :=
  cov_of_eq_pullWithin_subset hx hy hs hf ht hm hi hb (fun _ _ => rfl)

lemma cov_of_pullWithin_subset {μ : Measure X} {w : X → ℝ}
    (hb : b.EquivariantOn (f '' t)) (hc : ChangeOfVariables μ (b.pullWithin f s).volume id t w) :
    ChangeOfVariables μ b.volume f t w :=
  ((cov_pullWithin_subset hx hy hs hf ht hm hi hb).comp hc (mapsTo_id _)).congr_weight
    fun _ _ => mul_one _

lemma cov_subset (hd : d.RegularPositiveOn t) (hb : b.RegularOn (f '' t))
    (hp : ∀ y ∈ f '' t, ∀ e, 0 ≤ b y e) :
    ChangeOfVariables d.volume b.volume f t ((b.pullWithin f s).ratio d) :=
  cov_of_pullWithin_subset hx hy hs hf ht hm hi hb.equivariant
    (cov_ratio hx hd (hb.pullWithin_subset hy hs hf ht (mapsTo_image ..)) hm
      (fun _ hx' _ => hp _ (mem_image_of_mem _ hx') _))

end

section

variable (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
  (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
include hx hy hs hm hf hi

lemma integral_pullWithin (h : σ.EquivariantOn (f '' s)) :
    (σ.pullWithin f s).integral s = σ.integral (f '' s) :=
  integral_pullWithin_subset hx hy hs hf Subset.rfl hm hi h

lemma integrable_pullWithin (h : σ.EquivariantOn (f '' s)) :
    (σ.pullWithin f s).Integrable s ↔ σ.Integrable (f '' s) :=
  integrable_pullWithin_subset hx hy hs hf Subset.rfl hm hi h

lemma cov_pullWithin (hb : b.EquivariantOn (f '' s)) :
    ChangeOfVariables (b.pullWithin f s).volume b.volume f s (fun _ => 1) :=
  cov_pullWithin_subset hx hy hs hf Subset.rfl hm hi hb

lemma cov (hd : d.RegularPositiveOn s) (hb : b.RegularOn (f '' s))
    (hp : ∀ y ∈ f '' s, ∀ e, 0 ≤ b y e) :
    ChangeOfVariables d.volume b.volume f s ((b.pullWithin f s).ratio d) :=
  cov_subset hx hy hs hf Subset.rfl hm hi hd hb hp

lemma cov_ref :
    ChangeOfVariables (referenceMeasure X n) (referenceMeasure Y n) f s (((referenceDensity Y n).pullWithin f s).ratio (referenceDensity X n)) :=
  cov_ref_subset hx hy hs hf Subset.rfl hm hi

end

/-! ## Unit frames -/

section

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {e : (D n) →L[ℝ] E} {s t : Set E}
  {d : Density E n ℝ} {ρ : Density E n V} {f : E → Y}
  (he : UnitFrame μ e)
include he

lemma UnitFrame.cov_ref (hm : MeasurableSet s) :
    ChangeOfVariables μ (referenceMeasure E n) _root_.id s (fun x => referenceDensity E n x e) := by
  refine ChangeOfVariables.mono (s := univ) ?_ (subset_univ _) hm
  have c := ChangeOfVariables.of_preserving he.measurePreserving
    (e.continuous.measurableEmbedding he.bijective.injective) MeasurableSet.univ
  have h := ref_goodPosOn E n
  refine c.of_comp (by rw [image_univ, he.bijective.surjective.range_eq])
    (.subtype_coe MeasurableSet.univ)
    (h.toRegularOn.continuousOn_normed e).domRestrict.measurable
    (fun _ hx => (h.positiveOn _ hx _ he.bijective).le) ?_
  refine (refVolume E he.finrank e univ .univ uniqueDiffOnLeaves_univ (Smooth.of_contDiff e.contDiff).smoothOn
    he.bijective.injective.injOn).congr_weight fun x _ => ?_
  beta_reduce
  rw [one_mul, diffWithin_selfModel, fderivWithin_univ, e.fderiv]

lemma UnitFrame.integral_eq (hm : MeasurableSet s) (h : ρ.EquivariantOn s) :
    ρ.integral s = ∫ x in s, ρ x e ∂μ := by
  have H := (he.cov_ref hm).integral_image (ρ.ratio (referenceDensity E n))
  rw [image_id] at H
  exact H.trans (setIntegral_congr_fun hm fun _ hx =>
    (ref_goodPosOn E n).smul_ratio he.finrank (mem_univ _) (h _ hx) e)

lemma UnitFrame.integrable_iff (hm : MeasurableSet s) (h : ρ.EquivariantOn s) :
    ρ.Integrable s ↔ IntegrableOn (fun x => ρ x e) s μ := by
  have H := (he.cov_ref hm).integrableOn_image (ρ.ratio (referenceDensity E n))
  rw [image_id] at H
  exact H.trans (integrableOn_congr_fun (fun _ hx =>
    (ref_goodPosOn E n).smul_ratio he.finrank (mem_univ _) (h _ hx) e) hm)

lemma UnitFrame.cov_volume (hm : MeasurableSet s) (hd : d.RegularOn s)
    (hp : ∀ x ∈ s, ∀ e, 0 ≤ d x e) :
    ChangeOfVariables μ d.volume _root_.id s (fun x => d x e) :=
  ((hd.cov_ref he.finrank hm hp).comp (he.cov_ref hm) (mapsTo_id _)).congr_weight
    fun _ hx => (ref_goodPosOn E n).smul_ratio he.finrank (mem_univ _) (hd.equivariant _ hx) e

lemma UnitFrame.cov_subset (hy : Module.finrank ℝ F = n) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t)
    (hb : b.RegularOn (f '' t)) (hp : ∀ y ∈ f '' t, ∀ e, 0 ≤ b y e) :
    ChangeOfVariables μ b.volume f t (fun x => b (f x) ((diffWithin f s x).comp e)) :=
  cov_of_pullWithin_subset he.finrank hy hs hf ht hm hi hb.equivariant
    (he.cov_volume hm (hb.pullWithin_subset hy hs hf ht (mapsTo_image ..))
      (fun _ hx _ => hp _ (mem_image_of_mem _ hx) _))

lemma UnitFrame.cov (hy : Module.finrank ℝ F = n) (hs : UniqueDiffOnLeaves s)
    (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
    (hb : b.RegularOn (f '' s)) (hp : ∀ y ∈ f '' s, ∀ e, 0 ≤ b y e) :
    ChangeOfVariables μ b.volume f s (fun x => b (f x) ((diffWithin f s x).comp e)) :=
  he.cov_subset hy hs hf Subset.rfl hm hi hb hp

lemma UnitFrame.volume_apply (hm : MeasurableSet s) (h : d.EquivariantOn s) :
    d.volume s = ∫⁻ x in s, ENNReal.ofReal (d x e) ∂μ := by
  have hr := ref_goodPosOn E n
  have H := (he.cov_ref hm).lintegral_image (fun x => ENNReal.ofReal (d.ratio (referenceDensity E n) x))
  rw [image_id] at H
  rw [volume, withDensity_apply _ hm, H]
  refine setLIntegral_congr_fun hm fun x hx => ?_
  simp only [_root_.id_eq, ←ENNReal.ofReal_mul (hr.nonneg he.finrank (mem_univ _) _)]
  exact congrArg ENNReal.ofReal (hr.smul_ratio he.finrank (mem_univ x) (h x hx) e)

lemma UnitFrame.volume_eq (h : d.EquivariantOn univ) (h1 : ∀ x, d x e = 1) : d.volume = μ := by
  ext u hu
  simp [he.volume_apply hu (h.mono (subset_univ u)), h1]

end

end Density

end Yamabe.Manifolds

end

end

end OAI
