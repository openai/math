module

public import OAI.Yamabe.Manifolds.Density.Basic
public import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
public import OAI.Yamabe.Manifolds.Density.LocalParametrization
import Mathlib.MeasureTheory.Function.Jacobian

namespace OAI

/-! Transporting change of variables from Euclidean domains. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

lemma ChangeOfVariables.euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s t : Set E} {f : E → E}
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t) :
    ChangeOfVariables μ μ f t (fun x => |(diffWithin f s x).det|) := by
  simp only [diffWithin_selfModel]
  have hc := hf.contDiffOn.continuousOn_fderivWithin hs.uniqueDiffOn (by simp)
  refine ⟨hm, (hf.continuousOn.mono ht).measurableEmbedding hm hi,
    (ContinuousLinearMap.continuous_det.abs.comp (hc.mono ht).domRestrict).measurable,
    fun _ _ => abs_nonneg _, fun u hu hmu =>
      (lintegral_abs_det_fderiv_eq_addHaar_image μ hmu ?_ (hi.mono hu)).symm⟩
  exact fun _ hx =>
    (hf.contDiffOn.differentiableOn (by simp) _ (ht (hu hx))).hasFDerivWithinAt.mono (hu.trans ht)

universe u v

venues.{u,v} X E (n := 1)

variable {n : ℕ}

local notation:arg "D" n:arg => Fin n → ℝ

namespace Density

local notation "vol" => MeasureTheory.volume

def jacobian (d : Density X n ℝ) (p : (D n) → X) (c : Set (D n)) (x : D n) : ℝ :=
  d (p x) (diffWithin p c x)

variable {d : Density X n ℝ} {μ : Measure X}
  {p f : (D n) → X} {c s t : Set (D n)} {q : X → D n}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma ChartParametrization.jacobian_pos (hp : ChartParametrization p c q)
    (hd : d.PositiveOn univ) (x) (hx : x ∈ c) :
    0 < d.jacobian p c x := hd _ (mem_univ _) _ (hp.diffWithin_bijective hx)

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] in
/-- ChangeOfVariables local on the target. -/
private lemma ChartParametrization.cov (hp : ChartParametrization p c q) (hd : d.EquivariantOn univ)
    (hc : ChangeOfVariables vol μ p c (d.jacobian p c))
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t) :
    ChangeOfVariables vol μ f (f ⁻¹' (p '' c) ∩ t) (d.jacobian f s) := by
  let u := p '' c
  let a := f ⁻¹' u ∩ s
  let b := f ⁻¹' u ∩ t
  have ha : a ⊆ s := inter_subset_right
  have ua : UniqueDiffOnLeaves a := hs.mono_of_mem fun _ hx =>
    ⟨ha hx, inter_mem ((hf.continuousOn _ hx.2) (hp.isOpen.mem_nhds hx.1)) self_mem_nhdsWithin⟩
  have hb : b ⊆ a := inter_subset_inter_right _ ht
  have mb : MeasurableSet b := by
    have e : b = Subtype.val '' ((t.domRestrict f) ⁻¹' u) := by
      rw [domRestrict_eq, preimage_comp, image_preimage_eq_inter_range, Subtype.range_val]
    exact e.symm ▸ (MeasurableEmbedding.subtype_coe hm).measurableSet_image'
      ((hf.continuousOn.mono ht).domRestrict.measurable hp.isOpen.measurableSet)
  have hqf := hp.smoothOn_inv.comp (hf.mono ha) (fun _ hx => hx.1)
  have mqf : MapsTo (q ∘ f) a c := fun _ hx => hp.mapsTo hx.1
  have iqf : InjOn (q ∘ f) b :=
    hp.leftInvOn_image.injOn.comp (hi.mono inter_subset_right) (fun _ hx => hx.1)
  have hf' : EqOn (p ∘ q ∘ f) f a := fun _ hx => hp.leftInvOn_image hx.1
  refine (hc.comp (ChangeOfVariables.euclidean vol ua hqf hb mb iqf) (mqf.mono_left hb)).congr
    (hf'.mono hb) (fun x hx => ?_)
  have hx' := hb hx
  have h' : d.jacobian f s x = d ((p ∘ q ∘ f) x) (diffWithin (p ∘ q ∘ f) a x) := by
    rw [hf' hx', diffWithin_congr_on hx' hf', diffWithin_mono hx' ua (hf _ (ha hx')) ha]
    rfl
  rw [h', diffWithin_comp hx' ua (hp.smoothOn _ (mqf hx')) (hqf _ hx') mqf, hd _ (mem_univ _)]
  rfl

structure Reference (d : Density X n ℝ) : Prop extends RegularPositiveOn d univ where
  dim : Module.finrank ℝ E = n
  continuous_jacobian : ∀ {f s}, UniqueDiffOnLeaves s → SmoothOn 1 f s → ContinuousOn (d.jacobian f s) s

variable (h : Reference d)
include h

omit [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
lemma Reference.cov_of_plaque
    (hl : ∀ x : X, ∃ p c q, ChartParametrization p c q ∧ x ∈ p '' c ∧ ChangeOfVariables vol μ p c (d.jacobian p c))
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t) :
    ChangeOfVariables vol μ f t (d.jacobian f s) := by
  have hc := hf.continuousOn.mono ht
  refine ChangeOfVariables.glue hm (hc.measurableEmbedding hm hi)
    ((h.continuous_jacobian hs hf).mono ht).domRestrict.measurable
    (fun _ _ => h.toRegularPositiveOn.nonneg h.dim (mem_univ _) _) fun x hx => ?_
  obtain ⟨p, c, q, hp, hx', hv⟩ := hl (f x)
  exact ⟨_, inter_subset_right,
    inter_mem ((hc x hx) (hp.isOpen.mem_nhds hx')) self_mem_nhdsWithin,
    hp.cov h.equivariant hv hs hf ht hm hi⟩

omit h [FiniteDimensional ℝ E] [RegularModel X 1] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma IsReferenceMeasure.cov_plaque (hv : d.IsReferenceMeasure μ) (hp : ChartParametrization p c q) :
    ChangeOfVariables vol μ p c (d.jacobian p c) :=
  hv _ _ hp.measurableSet hp.uniqueDiffOnLeaves hp.smoothOn hp.injOn

lemma Reference.cov_subset (hv : d.IsReferenceMeasure μ)
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MeasurableSet t) (hi : InjOn f t) :
    ChangeOfVariables vol μ f t (d.jacobian f s) := by
  refine h.cov_of_plaque (fun x => ?_) hs hf ht hm hi
  obtain ⟨p, c, q, hp, hx⟩ := exists_plaque h.dim x
  exact ⟨p,c,q,hp,hx,hv.cov_plaque hp⟩

lemma Reference.exists_refVolume : ∃ μ, d.IsReferenceMeasure μ := by
  choose p c q hp hx using exists_plaque (X := X) h.dim
  let u x := p x '' c x
  have hloc (x) : ∃ μ, ChangeOfVariables vol μ (p x) (c x) (d.jacobian (p x) (c x)) :=
    ChangeOfVariables.exists_target vol (hp x).measurableSet
      ((hp x).smoothOn.continuousOn.measurableEmbedding (hp x).measurableSet (hp x).injOn)
      (h.continuous_jacobian (hp x).uniqueDiffOnLeaves (hp x).smoothOn).domRestrict.measurable
      (fun z hz => ((hp x).jacobian_pos h.positiveOn z hz).le)
  choose m hm using hloc
  have hover (x y) : (m x).restrict (u x ∩ u y) = (m y).restrict (u x ∩ u y) := by
    have hxy := (hp x).cov h.equivariant (hm x) (hp y).uniqueDiffOnLeaves (hp y).smoothOn
      Subset.rfl (hp y).measurableSet (hp y).injOn
    have he := hxy.target_unique ((hm y).mono inter_subset_right hxy.measurableSet)
    rw [image_preimage_inter] at he
    exact he
  obtain ⟨μ, hμ⟩ := ChangeOfVariables.exists_glue u (fun x => (hp x).isOpen.measurableSet) m hover
  exact ⟨μ, fun _ _ hm' hs hf hi => h.cov_of_plaque
    (fun x => ⟨_, _, _, hp x, hx x, (hm x).target_congr (hμ x).symm⟩)
    hs hf Subset.rfl hm' hi⟩

lemma Reference.openPos (hv : d.IsReferenceMeasure μ) : μ.IsOpenPosMeasure := by
  refine ⟨fun u hu hne hz => ?_⟩
  obtain ⟨x, hi, hx⟩ := dense_inside.exists_mem_open hu hne
  obtain ⟨p, c, q, hp, hx'⟩ := exists_plaque h.dim x
  have he := (hv.cov_plaque hp).image_null_iff (hp.jacobian_pos h.positiveOn)
    (inter_subset_right (s := p ⁻¹' u))
  have hc := hp.mem_nhds hx' hi
  have hn : p ⁻¹' u ∩ c ∈ 𝓝 (q x) :=
    inter_mem ((hp.smoothOn.continuousOn.continuousAt hc)
      (hu.mem_nhds (by rwa [hp.leftInvOn_image hx']))) hc
  exact (Measure.measure_pos_of_mem_nhds vol hn).ne' (he.mp
    (measure_mono_null (image_subset_iff.mpr inter_subset_left) hz))

end Density

lemma ChangeOfVariables.image_finite_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {s w}
    (h : ChangeOfVariables μ ν f s w) :
    ν (f '' s) < ∞ ↔ IntegrableOn w s μ := by
  simpa [integrableOn_const_iff] using h.integrableOn_image (fun _ => (1 : ℝ))

lemma Density.Reference.locallyFinite {d : Density X n ℝ} {μ : Measure X}
    (h : Reference d) (hv : d.IsReferenceMeasure μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, c, q, hp, hx⟩ := exists_plaque h.dim x
  obtain ⟨K,hK,hn,hs⟩ := exists_compact_subset hp.isOpen hx
  have hqK := hK.image_of_continuousOn (hp.smoothOn_inv.continuousOn.mono hs)
  have hs' := (hp.mapsTo.mono_left hs).image_subset
  refine ⟨K, mem_interior_iff_mem_nhds.mp hn, ?_⟩
  rw [←(hp.leftInvOn_image.mono hs).image_image,
    ((hv.cov_plaque hp).mono hs' hqK.measurableSet).image_finite_iff]
  exact ((h.continuous_jacobian hp.uniqueDiffOnLeaves hp.smoothOn).mono hs').integrableOn_compact hqK

end Yamabe.Manifolds

end

end

end OAI
