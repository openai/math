module

public import OAI.Yamabe.Manifolds.Density.MetricMeasure
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Exists

namespace OAI

/-! Product measures. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace ChangeOfVariables

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {f : X → X'} {g : Y → Y'}

lemma map_prod_map_ae (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map (Prod.map f g) := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk,
    Measure.map_prod_map _ _ hf.measurable_mk hg.measurable_mk]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae hg.ae_eq_mk] with p hp hp'
  exact Prod.ext hp.symm hp'.symm

lemma prod {μ' : Measure X'} {ν' : Measure Y'} [SFinite μ'] [SFinite ν']
    {s : Set X} {t : Set Y} {w : X → ℝ} {v : Y → ℝ}
    (hf : ChangeOfVariables μ μ' f s w) (hg : ChangeOfVariables ν ν' g t v) :
    ChangeOfVariables (μ.prod ν) (μ'.prod ν') (Prod.map f g) (s ×ˢ t) (fun p => w p.1 * v p.2) := by
  let e := MeasurableEquiv.Set.prod s t
  have hm := hf.measurableSet.prod hg.measurableSet

  refine of_map_restrict hm
    ((hf.embedding.prodMap hg.embedding).comp e.measurableEmbedding)
    ((hf.measurable.comp e.measurable.fst).mul (hg.measurable.comp e.measurable.snd))
    (fun p hp => mul_nonneg (hf.nonneg _ hp.1) (hg.nonneg _ hp.2)) ?_
  rw [prodMap_image_prod, ←Measure.prod_restrict, ←hf.map_restrict, ←hg.map_restrict,
    map_prod_map_ae hf.aemeasurable_map hg.aemeasurable_map]
  congr 1
  rw [restrict_withDensity hm, restrict_withDensity hf.measurableSet,
    restrict_withDensity hg.measurableSet, prod_withDensity₀ hf.aemeasurable.ennreal_ofReal
      hg.aemeasurable.ennreal_ofReal, Measure.prod_restrict]
  apply withDensity_congr_ae
  exact (ae_restrict_mem hm).mono fun p hp => ENNReal.ofReal_mul (hf.nonneg _ hp.1)

end ChangeOfVariables

section
variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y 1]
variable {A G : Type*} [TopologicalSpace A] [Space A] [Model A G]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [RegularModel A 1]
variable {B H : Type*} [TopologicalSpace B] [Space B] [Model B H]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [RegularModel B 1]

lemma Density.diffWithin_prodMap {p : A → X} {q : B → Y}
    {s : Set A} {t : Set B} {z : A × B}
    (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t) (hz : z ∈ s ×ˢ t)
    (hp : SmoothWithin 1 p s z.1) (hq : SmoothWithin 1 q t z.2) :
    diffWithin (Prod.map p q) (s ×ˢ t) z =
      (diffWithin p s z.1).prodMap (diffWithin q t z.2) := by
  have hu := hs.prod ht
  have h1 : MapsTo Prod.fst (s ×ˢ t) s := fun _ h => h.1
  have h2 : MapsTo Prod.snd (s ×ˢ t) t := fun _ h => h.2
  refine (diffWithin_prodMk hz hu (hp.comp smoothWithin_fst h1) (hq.comp smoothWithin_snd h2)).trans ?_
  rw [diffWithin_comp hz hu hp smoothWithin_fst h1, diffWithin_comp hz hu hq smoothWithin_snd h2,
    diffWithin_prod1 hz hu, diffWithin_prod2 hz hu]
  rfl

end

universe u v u' v'

venues.{u,v} X E (n := 1)

venues.{u',v'} Y F (n := 1)

variable {n m : ℕ}

local notation:arg "D" n:arg => Fin n → ℝ

namespace Density

section

variable {d : Density X n ℝ} {b : Density Y m ℝ} {r : Density (X × Y) (n+m) ℝ}
  (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = m)
  (hd : d.RegularPositiveOn univ) (hb : b.RegularPositiveOn univ) (hr : r.RegularPositiveOn univ)
  (ha : ∀ x y e f, r (x,y) (append e f) = d x e * b y f)

local notation "vol" => MeasureTheory.volume

include hx hd in
lemma RegularPositiveOn.cov_plaque {p : (D n) → X} {s q} (hp : ChartParametrization p s q) :
    ChangeOfVariables vol d.volume p s (d.jacobian p s) := by
  refine ((UnitFrame.id n).cov hx hp.uniqueDiffOnLeaves hp.measurableSet hp.smoothOn hp.injOn
    (hd.toRegularOn.mono (subset_univ _)) (fun _ _ => hd.nonneg hx (mem_univ _))).congr_weight
    fun _ _ => ?_
  simp only [ContinuousLinearMap.comp_id, jacobian]

include hx hy hd hb hr ha

lemma volume_prod : r.volume = d.volume.prod b.volume := by
  have := hd.toRegularOn.isLocallyFiniteMeasure hx
  have := hb.toRegularOn.isLocallyFiniteMeasure hy
  rw [←Measure.restrict_univ (μ := r.volume),
    ←Measure.restrict_univ (μ := d.volume.prod b.volume)]
  refine ChangeOfVariables.restrict_glue fun z _ => ?_
  obtain ⟨p,s,_,hp,hzp⟩ := exists_plaque hx z.1
  obtain ⟨q,t,_,hq,hzq⟩ := exists_plaque hy z.2
  refine ⟨(p '' s) ×ˢ (q '' t), subset_univ _, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact (hp.isOpen.prod hq.isOpen).mem_nhds ⟨hzp,hzq⟩
  rw [←prodMap_image_prod]
  symm
  apply ((hd.cov_plaque hx hp).prod (hb.cov_plaque hy hq)).target_unique
  have hso : SmoothOn 1 (Prod.map p q) (s ×ˢ t) :=
    (hp.smoothOn.comp smoothOn_fst (fun _ h => h.1)).prodMk (hq.smoothOn.comp smoothOn_snd (fun _ h => h.2))
  have hn : Module.finrank ℝ (E × F) = n + m := by rw [Module.finrank_prod, hx, hy]
  refine (((UnitFrame.id n).append (UnitFrame.id m)).cov hn (hp.uniqueDiffOnLeaves.prod hq.uniqueDiffOnLeaves)
    (hp.measurableSet.prod hq.measurableSet) hso (hp.injOn.prodMap hq.injOn)
    (hr.toRegularOn.mono (subset_univ _)) (fun _ _ => hr.nonneg hn (mem_univ _))).congr_weight
    (fun w hw => ?_)
  beta_reduce
  rw [diffWithin_prodMap hp.uniqueDiffOnLeaves hq.uniqueDiffOnLeaves hw (hp.smoothOn _ hw.1) (hq.smoothOn _ hw.2)]
  exact ha _ _ (diffWithin p s w.1) (diffWithin q t w.2)

end

end Density

namespace Riemannian

variable {g : Riemannian X} {h : Riemannian Y} {k l : ℕ∞}

open scoped Yamabe.NormedInstances in
set_option maxSynthPendingDepth 8 in
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma SmoothMetric.cross_zero (hg : g.SmoothMetric k) (hh : h.SmoothMetric l) :
    (g.cross h).SmoothMetric 0 := by
  intro z
  have g₁ := Bundle.SmoothFiberMetricWithin.comp (f := Prod.fst) (u := univ) (y := z)
    (Bundle.SmoothFiberMetricWithin.of_le (hg _) zero_le) smoothWithin_fst (mapsTo_univ ..)
  have g₂ := Bundle.SmoothFiberMetricWithin.comp (f := Prod.snd) (u := univ) (y := z)
    (Bundle.SmoothFiberMetricWithin.of_le (hh _) zero_le) smoothWithin_snd (mapsTo_univ ..)
  refine ⟨?_, (g₁.2.and g₂.2).mono (fun _ h => h.1.cross h.2)⟩
  have π₁ := (smoothWithin_fst : SmoothWithin 1 _ _ z).smoothSectionWithin_diffWithin (m := 0) (by simp) (mem_univ _) uniqueDiffOnLeaves_univ
  have π₂ := (smoothWithin_snd : SmoothWithin 1 _ _ z).smoothSectionWithin_diffWithin (m := 0) (by simp) (mem_univ _) uniqueDiffOnLeaves_univ
  rw [show diffWithin Prod.fst univ = _ from funext (diff_prod1 (X := X) (Y := Y))] at π₁
  rw [show diffWithin Prod.snd univ = _ from funext (diff_prod2 (X := X) (Y := Y))] at π₂
  exact (g₁.smoothSectionWithin.gram_pull π₁).add (g₂.smoothSectionWithin.gram_pull π₂)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X 1] in
lemma SmoothMetric.density_goodPosOn (hg : g.SmoothMetric k) (n : ℕ) :
    (g.density n).RegularPositiveOn univ :=
  SmoothMetricOn.density_goodPosOn (fun x _ => hg x) n

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X 1] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y 1] in
lemma density_append (hg : g.SmoothMetric k) (h : Riemannian Y) (x y)
    (e : (D n) →L[ℝ] E) (f : (D m) →L[ℝ] F) :
    (g.cross h).density _ (x,y) (Density.append e f) = g.density _ x e * h.density _ y f :=
  Gram.density_cross _ _ _ _ (Bundle.SmoothFiberMetricWithin.isGram (hg x))

lemma volumeMeasure_cross (hg : g.SmoothMetric k) (hh : h.SmoothMetric l) :
    (g.cross h).volumeMeasure = g.volumeMeasure.prod h.volumeMeasure := by
  rw [←volume_density Module.finrank_prod]
  exact Density.volume_prod rfl rfl (hg.density_goodPosOn _) (hh.density_goodPosOn _)
    ((hg.cross_zero hh).density_goodPosOn _) (density_append hg h)

end Riemannian

namespace Density

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Mixed Bochner/density formula using any fixed frame on the left.
`hl` allows transporting the degree along `1 + m = m + 1`, for example. -/
lemma integral_prod_frame {l : ℕ} {ρ : Density (X × Y) l V} {s : Set X} {t : Set Y}
    {g : Riemannian X} {k : ℕ∞} {e : (D n) →L[ℝ] E}
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = m) (hl : n + m = l)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hρ : ρ.EquivariantOn (s ×ˢ t)) (hi : ρ.Integrable (s ×ˢ t))
    (hg : g.SmoothMetric k) (he : Bijective e) :
    ρ.integral (s ×ˢ t) = ∫ x in s, (g.density n x e)⁻¹ •
      Density.integral (fun y f => ρ (x,y) (castFrame hl (append e f))) t ∂g.volumeMeasure := by
  subst l
  obtain ⟨h,hh⟩ := Riemannian.exists_smoothMetric_zero Y
  have := hg.isLocallyFiniteMeasure
  have := hh.isLocallyFiniteMeasure
  have hn : Module.finrank ℝ (E × F) = n + m := by rw [Module.finrank_prod, hx, hy]
  have hc := ((hg.cross_zero hh).density_goodPosOn (n+m)).mono (subset_univ (s ×ˢ t))
  have ht' := (hh.density_goodPosOn m).mono (subset_univ t)
  rw [hc.integrable_iff hn (hs.prod ht), Riemannian.volume_density hn, Riemannian.volumeMeasure_cross hg hh] at hi
  rw [hc.integral_eq hn (hs.prod ht), Riemannian.volume_density hn, Riemannian.volumeMeasure_cross hg hh,
    setIntegral_prod _ hi]
  refine setIntegral_congr_fun hs fun x hx' => ?_
  rw [ht'.integral_eq hy ht, Riemannian.volume_density hy, ←MeasureTheory.integral_smul]
  refine setIntegral_congr_fun ht fun y hy' => ?_
  have hz : (x,y) ∈ s ×ˢ t := ⟨hx',hy'⟩
  rw [(hρ _ hz).ratio_eq (hc.equivariant _ hz) (append_bijective e _ he (someFrame_bijective hy)),
    Riemannian.density_append hg, mul_inv, ←smul_smul]
  rfl

lemma integral_prod {ρ : Density (X × Y) (n+m) V} {s : Set X} {t : Set Y}
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = m)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hρ : ρ.EquivariantOn (s ×ˢ t)) (hi : ρ.Integrable (s ×ˢ t)) :
    ρ.integral (s ×ˢ t) =
      Density.integral (fun x e => Density.integral (fun y f => ρ (x,y) (append e f)) t) s := by
  obtain ⟨g,hg⟩ := Riemannian.exists_smoothMetric_zero X
  rw [((hg.density_goodPosOn n).mono (subset_univ s)).integral_eq hx hs, Riemannian.volume_density hx]
  exact integral_prod_frame hx hy rfl hs ht hρ hi hg (someFrame_bijective hx)

lemma UnitFrame.integral_prod [MeasurableSpace E] [BorelSpace E]
    {l : ℕ} {ρ : Density (E × Y) l V} {s : Set E} {t : Set Y}
    {μ : Measure E} {e : (D n) →L[ℝ] E}
    (he : UnitFrame μ e) (hy : Module.finrank ℝ F = m) (hl : n + m = l)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hρ : ρ.EquivariantOn (s ×ˢ t)) (hi : ρ.Integrable (s ×ˢ t)) :
    ρ.integral (s ×ˢ t) = ∫ x in s,
      Density.integral (fun y f => ρ (x,y) (castFrame hl (Density.append e f))) t ∂μ := by
  obtain ⟨g,hg⟩ := Riemannian.exists_smoothMetric_zero E
  let f (x) := Density.integral (fun y f => ρ (x,y) (castFrame hl (Density.append e f))) t
  have hd := (hg.density_goodPosOn n).mono (subset_univ s)
  have h := (he.cov_volume hs hd.toRegularOn
    (fun _ _ _ => Gram.density_nonneg ..)).integral_image fun x => (g.density n x e)⁻¹ • f x
  rw [image_id, Riemannian.volume_density he.finrank] at h
  refine (integral_prod_frame he.finrank hy hl hs ht hρ hi hg he.bijective).trans
    (h.trans (setIntegral_congr_fun hs fun x hx => ?_))
  exact smul_inv_smul₀ (hd.positiveOn x hx e he.bijective).ne' (f x)

lemma integral_slice {ρ : Density (ℝ × Y) (m+1) V} {s : Set ℝ} {t : Set Y}
    (hy : Module.finrank ℝ F = m)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hρ : ρ.EquivariantOn (s ×ˢ t)) (hi : ρ.Integrable (s ×ˢ t)) :
    ρ.integral (s ×ˢ t) = ∫ x in s,
      Density.integral (fun y f => ρ (x,y) (cons f)) t := by
  simp only [cons_eq_append]
  exact UnitFrame.real.integral_prod hy (Nat.add_comm 1 m) hs ht hρ hi

end Density

end Yamabe.Manifolds

end

end

end OAI
