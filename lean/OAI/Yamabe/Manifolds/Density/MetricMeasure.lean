module
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.Yamabe.Manifolds.Density.Measure
public import OAI.Yamabe.Manifolds.Riemannian.Riemannian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace OAI

/-! Volume of a metric and change of variables. -/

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

variable {r r' : ℕ∞}

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

lemma Density.UnitFrame.orthonormalBasis (b : OrthonormalBasis (Fin n) ℝ H) :
    Density.UnitFrame MeasureTheory.volume (Density.ofCol b) := by
  rw [←b.addHaar_eq_volume]
  exact .addHaar b.toBasis

variable (H)

/-- For the measure space instance from the inner product space. -/
lemma Riemannian.volumeMeasure_std : Riemannian.volumeMeasure (fun _ : H => Gram.std H) = volume := by
  let b := stdOrthonormalBasis ℝ H
  exact (Density.UnitFrame.orthonormalBasis b).volume_eq (Riemannian.density_equivOn _) (fun _ =>
    Gram.density_of_orthonormal _ _ (by
      rw [Density.col_ofCol]
      exact b.inner_eq_ite))

end

namespace Riemannian

variable {g g' : Riemannian X} {h : Riemannian Y} {s t : Set X} {f : X → Y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma SmoothMetricOn.integral_eq (hg : g.SmoothMetricOn r s) (hx : Module.finrank ℝ E = n)
    (hm : MeasurableSet s) (ρ : Density X n V) :
    ρ.integral s = ∫ x in s, ρ.ratio (g.density n) x ∂g.volumeMeasure := by
  subst n
  exact (hg.density_goodPosOn _).integral_eq rfl hm ρ

lemma SmoothMetricOn.integrable_iff (hg : g.SmoothMetricOn r s) (hx : Module.finrank ℝ E = n)
    (hm : MeasurableSet s) {ρ : Density X n V} :
    ρ.Integrable s ↔ IntegrableOn (ρ.ratio (g.density n)) s g.volumeMeasure := by
  subst n
  exact (hg.density_goodPosOn _).integrable_iff rfl hm

lemma SmoothMetricOn.volumeMeasure_lt_top (hg : g.SmoothMetricOn r s) (hs : IsCompact s) :
    g.volumeMeasure s < ∞ :=
  (hg.density_goodPosOn _).toRegularOn.volume_lt_top rfl hs

lemma SmoothMetricOn.volumeMeasure_pos_of_mem_nhds (hg : g.SmoothMetricOn r s) {x : X}
    (hs : s ∈ 𝓝 x) :
    0 < g.volumeMeasure s :=
  (hg.density_goodPosOn _).volume_pos_of_mem_nhds rfl hs

lemma SmoothMetricOn.isLocallyFiniteMeasure (hg : g.SmoothMetricOn r univ) :
    IsLocallyFiniteMeasure g.volumeMeasure :=
  (hg.density_goodPosOn _).toRegularOn.isLocallyFiniteMeasure rfl
lemma SmoothMetricOn.isOpenPosMeasure (hg : g.SmoothMetricOn r univ) :
    g.volumeMeasure.IsOpenPosMeasure :=
  (hg.density_goodPosOn _).isOpenPosMeasure rfl
lemma SmoothMetric.isLocallyFiniteMeasure (hg : g.SmoothMetric r) :
    IsLocallyFiniteMeasure g.volumeMeasure :=
  SmoothMetricOn.isLocallyFiniteMeasure (fun x _ => hg x)
lemma SmoothMetric.isOpenPosMeasure (hg : g.SmoothMetric r) : g.volumeMeasure.IsOpenPosMeasure :=
  SmoothMetricOn.isOpenPosMeasure (fun x _ => hg x)

/-- Compare two good metrics. -/
lemma cov_relativeDensity (hm : MeasurableSet s) (hg : g.SmoothMetricOn r s)
    (hg' : g'.SmoothMetricOn r' s) :
    ChangeOfVariables g.volumeMeasure g'.volumeMeasure id s (g'.relativeDensity g) := by
  rw [←ratio_density rfl]
  exact Density.cov_ratio rfl (hg.density_goodPosOn _) (hg'.density_goodPosOn _).toRegularOn hm
    (fun _ _ _ => Gram.density_nonneg ..)

section

variable (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
  (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
  (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t)
include hx hy hs hf ht hm hi

lemma cov_of_density_eq_subset
    (he : ∀ x ∈ t, ∀ e : (D n) →L[ℝ] E,
      (g x).density e = (h (f x)).density ((diffWithin f s x).comp e)) :
    ChangeOfVariables g.volumeMeasure h.volumeMeasure f t (fun _ => 1) := by
  rw [←volume_density hx, ←volume_density hy]
  exact Density.cov_of_eq_pullWithin_subset hx hy hs hf ht hm hi (density_equivOn _) fun x hx' =>
    funext (he x hx')
end

section

variable (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
  (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
  (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t)
include hdim hs hf ht hm hi

lemma cov_isometry_subset (he : EqOn g (h.pullWithin f s) t) :
    ChangeOfVariables g.volumeMeasure h.volumeMeasure f t (fun _ => 1) := by
  refine cov_of_density_eq_subset hdim rfl hs hf ht hm hi fun x hx e => ?_
  rw [he hx]
  exact Gram.density_pull ..

lemma cov_pullWithin_subset (h : Riemannian Y) :
    ChangeOfVariables (h.pullWithin f s).volumeMeasure h.volumeMeasure f t (fun _ => 1) :=
  cov_isometry_subset hdim hs hf ht hm hi (fun _ _ => rfl)

lemma cov_subset (hg : g.SmoothMetricOn r t) (hh : h.SmoothMetricOn r' (f '' t)) :
    ChangeOfVariables g.volumeMeasure h.volumeMeasure f t ((h.pullWithin f s).relativeDensity g) := by
  rw [←volume_density hdim, ←ratio_density hdim, density_pullWithin]
  exact Density.cov_subset hdim rfl hs hf ht hm hi (hg.density_goodPosOn _)
    (hh.density_goodPosOn _).toRegularOn (fun _ _ _ => Gram.density_nonneg ..)

omit hm hi [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma continuousOn_relativeDensity_pullWithin (hg : g.SmoothMetricOn r t)
    (hh : h.SmoothMetricOn r' (f '' t)) :
    ContinuousOn ((h.pullWithin f s).relativeDensity g) t := by
  rw [←ratio_density hdim, density_pullWithin]
  exact ((hh.density_goodPosOn _).toRegularOn.pullWithin_subset rfl hs hf ht (mapsTo_image ..)).continuousOn_ratio
    hdim (hg.density_goodPosOn _)

end

section

variable (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
  (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
include hx hy hs hm hf hi

lemma cov_of_density_eq
    (he : ∀ x ∈ s, ∀ e : (D n) →L[ℝ] E,
      (g x).density e = (h (f x)).density ((diffWithin f s x).comp e)) :
    ChangeOfVariables g.volumeMeasure h.volumeMeasure f s (fun _ => 1) :=
  cov_of_density_eq_subset hx hy hs hf Subset.rfl hm hi he

end

section

variable (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
  (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
include hdim hs hm hf hi

lemma cov_isometry (he : EqOn g (h.pullWithin f s) s) :
    ChangeOfVariables g.volumeMeasure h.volumeMeasure f s (fun _ => 1) :=
  cov_isometry_subset hdim hs hf Subset.rfl hm hi he

lemma cov_pullWithin (h : Riemannian Y) :
    ChangeOfVariables (h.pullWithin f s).volumeMeasure h.volumeMeasure f s (fun _ => 1) :=
  cov_pullWithin_subset hdim hs hf Subset.rfl hm hi h

lemma cov (hg : g.SmoothMetricOn r s) (hh : h.SmoothMetricOn r' (f '' s)) :
    ChangeOfVariables g.volumeMeasure h.volumeMeasure f s ((h.pullWithin f s).relativeDensity g) :=
  cov_subset hdim hs hf Subset.rfl hm hi hg hh

end

section

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {s t : Set E} {f : E → Y}
  {e : (D n) →L[ℝ] E}

lemma volumeMeasure_apply_unitFrame (he : Density.UnitFrame μ e) (g : Riemannian E)
    (hm : MeasurableSet s) :
    g.volumeMeasure s = ∫⁻ x in s, ENNReal.ofReal ((g x).density e) ∂μ := by
  rw [←volume_density he.finrank]
  exact he.volume_apply hm (density_equivOn _)

section

variable (hy : Module.finrank ℝ F = n)
  (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
  (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t)
include hy hs hf ht hm hi

lemma cov_unitFrame_subset (he : Density.UnitFrame μ e) (hh : h.SmoothMetricOn r (f '' t)) :
    ChangeOfVariables μ h.volumeMeasure f t (fun x => (h (f x)).density ((diffWithin f s x).comp e)) := by
  rw [←volume_density hy]
  exact he.cov_subset hy hs hf ht hm hi
    (hh.density_goodPosOn _).toRegularOn (fun _ _ _ => Gram.density_nonneg ..)

omit [MeasurableSpace E] [BorelSpace E] hm hi [FiniteDimensional ℝ E] [MeasurableSpace Y] [T2Space
    Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma continuousOn_jacobian (e : (D n) →L[ℝ] E) (hh : h.SmoothMetricOn r (f '' t)) :
    ContinuousOn (fun x => (h (f x)).density ((diffWithin f s x).comp e)) t :=
  ((hh.density_goodPosOn _).toRegularOn.pullWithin_subset hy hs hf ht
    (mapsTo_image ..)).continuousOn_normed e

end

section

variable (hy : Module.finrank ℝ F = n)
  (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
include hy hs hm hf hi

lemma cov_unitFrame (he : Density.UnitFrame μ e) (hh : h.SmoothMetricOn r (f '' s)) :
    ChangeOfVariables μ h.volumeMeasure f s (fun x => (h (f x)).density ((diffWithin f s x).comp e)) :=
  cov_unitFrame_subset hy hs hf Subset.rfl hm hi he hh

end

end

section

variable {s t : Set (D n)} {f : (D n) → Y}

lemma cov_fin_subset (hy : Module.finrank ℝ F = n) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t)
    (hh : h.SmoothMetricOn r (f '' t)) :
    ChangeOfVariables volume h.volumeMeasure f t (fun x => (h (f x)).density (diffWithin f s x)) := by
  have c : ChangeOfVariables volume h.volumeMeasure f t (fun x =>
      (h (f x)).density ((diffWithin f s x).comp (.id ℝ _))) :=
    cov_unitFrame_subset hy hs hf ht hm hi (.id n) hh
  simpa only [ContinuousLinearMap.comp_id] using c

lemma cov_fin (hy : Module.finrank ℝ F = n) (hs : UniqueDiffOnLeaves s)
    (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
    (hh : h.SmoothMetricOn r (f '' s)) :
    ChangeOfVariables volume h.volumeMeasure f s (fun x => (h (f x)).density (diffWithin f s x)) :=
  cov_fin_subset hy hs hf Subset.rfl hm hi hh

end

end Riemannian

/-! Arbitrary additive Haar normalizations on the source. -/

variable [MeasurableSpace E] [BorelSpace E]

lemma ChangeOfVariables.exists_const_haar (μ ν : Measure E)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ChangeOfVariables μ ν id univ (fun _ => c) := by
  let c := Measure.addHaarScalarFactor ν μ
  refine ⟨c, NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _),
    .univ, .subtype_coe .univ, measurable_const, fun _ _ => c.coe_nonneg, fun t _ _ => ?_⟩
  rw [image_id, setLIntegral_const, ENNReal.ofReal_coe_nnreal]
  rw [Measure.isAddLeftInvariant_eq_smul ν μ, Measure.smul_apply]
  rfl

lemma Riemannian.exists_cov_haar (μ : Measure E) [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {s : Set E} {f : E → Y} {h : Riemannian Y} (hs : UniqueDiffOnLeaves s)
    (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
    (hh : h.SmoothMetricOn r (f '' s))
    (hinj : ∀ x ∈ s, Injective (diffWithin f s x)) :
    ∃ w, ContinuousOn w s ∧ (∀ x ∈ s, 0 < w x) ∧ ChangeOfVariables μ h.volumeMeasure f s w := by
  let e := Density.someFrame E (Module.finrank ℝ F)
  have he : Bijective e := Density.someFrame_bijective hdim
  obtain ⟨c,hc,cc⟩ := ChangeOfVariables.exists_const_haar μ (Density.frameBasis e he).addHaar
  have cf := Riemannian.cov_unitFrame rfl hs hm hf hi (.frameBasis_addHaar e he) hh
  refine ⟨_, continuousOn_const.mul
    (Riemannian.continuousOn_jacobian rfl hs hf Subset.rfl e hh), fun x hx => mul_pos hc ?_,
    cf.comp (cc.mono (subset_univ _) hm) (mapsTo_id _)⟩
  have hg := (hh _ (mem_image_of_mem _ hx)).2.self_of_nhdsWithin (mem_insert ..)
  exact hg.density_pos ((hinj x hx).comp he.injective)

omit [MeasurableSpace E] [BorelSpace E]

variable (X) in
lemma Density.ref_nullSingletonClass [Nontrivial E]
    (hx : Module.finrank ℝ E = n) : NullSingletonClass (Density.referenceMeasure X n) := by
  have hn : 0 < n := hx ▸ Module.finrank_pos
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨p,c,q,hp,z,hz,rfl⟩ := Density.exists_plaque hx x
  rw [←image_singleton]
  exact ((Density.refVolume X hx).cov_plaque hp).image_null
    (singleton_subset_iff.mpr hz) (measure_singleton _)

lemma Density.volume_nullSingletonClass [Nontrivial E] (hx : Module.finrank ℝ E = n)
    (d : Density X n ℝ) : NullSingletonClass d.volume := by
  have := Density.ref_nullSingletonClass X hx
  exact ⟨fun _ => d.volume_ac (measure_singleton _)⟩

lemma Riemannian.volumeMeasure_nullSingletonClass [Nontrivial E] (g : Riemannian X) :
    NullSingletonClass g.volumeMeasure :=
  Density.volume_nullSingletonClass rfl _

end Yamabe.Manifolds

end

end

end OAI
