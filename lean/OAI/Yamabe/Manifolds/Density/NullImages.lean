module

public import OAI.Yamabe.Manifolds.Density.MetricMeasure
import Mathlib.MeasureTheory.Function.Jacobian

namespace OAI

/-! Null images of smooth maps. -/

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

local notation "vol" => MeasureTheory.volume

variable {m : ℕ} {s : Set X} {f : X → Y}

private lemma null_euclidean (hle : n ≤ m)
    {s : Set (D n)} {f : (D n) → (D m)} (hf : SmoothOn 1 f s)
    (hz : n = m → vol s = 0) :
    vol (f '' s) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  let e := splitAppend n k
  let t := e ⁻¹' (s ×ˢ ({0} : Set (D k)))
  let p := Prod.fst ∘ e
  have him : p '' t = s := by
    apply Subset.antisymm (image_subset_iff.mpr fun _ hx => hx.1)
    intro x hx
    refine ⟨e.symm (x,0), ?_, ?_⟩
    · rw [show t = _ ⁻¹' _ from rfl, mem_preimage, e.apply_symm_apply]
      exact ⟨hx,rfl⟩
    · rw [show p = _ ∘ _ from rfl, comp_apply, e.apply_symm_apply]
  have ht : vol t = 0 := by
    apply (splitAppend_preserving n k).preimage_null
    change (vol).prod vol _ = 0
    rw [Measure.prod_prod]
    rcases Nat.eq_zero_or_pos k with he|he
    · rw [hz (by omega), zero_mul]
    · have : Nonempty (Fin k) := ⟨⟨0,he⟩⟩
      rw [measure_singleton, mul_zero]
  rw [←him, ←image_comp]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero vol
    ((hf.contDiffOn.differentiableOn (by simp)).comp e.differentiable.fst.differentiableOn
      (fun _ hx => hx.1)) ht

lemma ChartParametrization.ref_null_iff (hx : Module.finrank ℝ E = n)
    {p : (D n) → X} {c q} (hp : ChartParametrization p c q) (hs : s ⊆ p '' c) :
    referenceMeasure X n s = 0 ↔ vol (p ⁻¹' s ∩ c) = 0 := by
  have h := ((refVolume X hx).cov_plaque hp).image_null_iff
    (hp.jacobian_pos (ref_goodPosOn X n).positiveOn) (inter_subset_right (s := p ⁻¹' s))
  rwa [image_preimage_inter, inter_eq_self_of_subset_left hs] at h

lemma null_glue {A B : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace B] {f : A → B} {s : Set A} {ν : Measure B}
    (hloc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, ν (f '' t) = 0) :
    ν (f '' s) = 0 := by
  choose! t hn hz using hloc
  obtain ⟨b,hb,hc,hcov⟩ := countable_cover_nhdsWithin hn
  refine measure_mono_null (image_mono hcov) ?_
  rw [image_iUnion₂, measure_biUnion_null_iff hc]
  exact fun _ hx => hz _ (hb hx)

lemma ref_image_zero (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = m)
    (hle : n ≤ m) (hf : SmoothOn 1 f s)
    (hz : n = m → referenceMeasure X n s = 0) :
    referenceMeasure Y m (f '' s) = 0 := by
  refine null_glue fun x hx' => ?_
  obtain ⟨p,c,q,hp,hx''⟩ := exists_plaque hx x
  obtain ⟨p',c',q',hp',hy'⟩ := exists_plaque hy (f x)
  let t := s ∩ p '' c ∩ f ⁻¹' (p' '' c')
  refine ⟨t, inter_mem (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hp.isOpen.mem_nhds hx'')))
    ((hf.continuousOn x hx') (hp'.isOpen.mem_nhds hy')), ?_⟩
  have ts : t ⊆ s := fun _ h => h.1.1
  have tp : t ⊆ p '' c := fun _ h => h.1.2
  have tp' : MapsTo f t (p' '' c') := fun _ h => h.2
  rw [hp'.ref_null_iff hy tp'.image_subset, hp'.preimage_eq,
    inter_eq_self_of_subset_left tp'.image_subset, ←image_comp]
  have him : p '' (p ⁻¹' t ∩ c) = t := by
    rw [image_preimage_inter, inter_eq_self_of_subset_left tp]
  rw [←him, ←image_comp]
  exact null_euclidean hle
    ((hp'.smoothOn_inv.comp (hf.mono ts) tp').comp (hp.smoothOn.mono inter_subset_right) (fun _ h => h.1))
    fun he => (hp.ref_null_iff hx tp).mp (measure_mono_null ts (hz he))

lemma ref_image_of_lt (hy : Module.finrank ℝ F = m)
    (hlt : Module.finrank ℝ E < Module.finrank ℝ F)
    (hf : SmoothOn 1 f s) : referenceMeasure Y m (f '' s) = 0 :=
  ref_image_zero rfl hy (by omega) hf (by omega)

lemma ref_image_null (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hf : SmoothOn 1 f s) (hz : referenceMeasure X n s = 0) :
    referenceMeasure Y n (f '' s) = 0 :=
  ref_image_zero hx hy le_rfl hf fun _ => hz

lemma volume_image_of_lt (b : Density Y m ℝ)
    (hy : Module.finrank ℝ F = m)
    (hlt : Module.finrank ℝ E < Module.finrank ℝ F)
    (hf : SmoothOn 1 f s) : b.volume (f '' s) = 0 :=
  b.volume_ac (ref_image_of_lt hy hlt hf)

lemma volume_image_null {d : Density X n ℝ} {t : Set X} (b : Density Y n ℝ)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hf : SmoothOn 1 f s) (hst : s ⊆ t) (hm : MeasurableSet t)
    (hd : d.RegularPositiveOn t) (hz : d.volume s = 0) :
    b.volume (f '' s) = 0 :=
  b.volume_ac (ref_image_null hx hy hf ((hd.volume_null_iff hx hm hst).mp hz))

section

variable [MeasurableSpace E] [BorelSpace E] {s : Set E}

lemma UnitFrame.ref_null_iff {μ : Measure E} {e : (D n) →L[ℝ] E}
    (he : UnitFrame μ e) : referenceMeasure E n s = 0 ↔ μ s = 0 := by
  simpa only [image_id] using (he.cov_ref .univ).image_null_iff
    (fun x hx => (ref_goodPosOn E n).positiveOn _ hx _ he.bijective) (subset_univ s)

lemma ref_null_iff_haar (μ : Measure E) [μ.IsAddHaarMeasure] (hx : Module.finrank ℝ E = n) :
    referenceMeasure E n s = 0 ↔ μ s = 0 := by
  have he := someFrame_bijective hx
  rw [(UnitFrame.frameBasis_addHaar _ he).ref_null_iff]
  obtain ⟨c,hc,h⟩ := ChangeOfVariables.exists_const_haar μ (frameBasis _ he).addHaar
  simpa only [image_id] using h.image_null_iff (fun _ _ => hc) (subset_univ s)

lemma ref_image_null_haar {f : E → Y} {μ : Measure E} [μ.IsAddHaarMeasure]
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hf : SmoothOn 1 f s) (hz : μ s = 0) : referenceMeasure Y n (f '' s) = 0 :=
  ref_image_null hx hy hf ((ref_null_iff_haar μ hx).mpr hz)

end

end Density

namespace Riemannian

variable {g : Riemannian X} {s t : Set X} {f : X → Y} {r : ℕ∞}

lemma volumeMeasure_image_of_lt (h : Riemannian Y)
    (hlt : Module.finrank ℝ E < Module.finrank ℝ F) (hf : SmoothOn 1 f s) :
    h.volumeMeasure (f '' s) = 0 :=
  Density.volume_image_of_lt _ rfl hlt hf

lemma SmoothMetricOn.volumeMeasure_null_iff_ref (hg : g.SmoothMetricOn r t)
    (hx : Module.finrank ℝ E = n)
    (hm : MeasurableSet t) (hst : s ⊆ t) :
    g.volumeMeasure s = 0 ↔ Density.referenceMeasure X n s = 0 := by
  subst n
  exact (hg.density_goodPosOn _).volume_null_iff rfl hm hst

lemma volumeMeasure_image_null (h : Riemannian Y)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hf : SmoothOn 1 f s)
    (hst : s ⊆ t) (hm : MeasurableSet t)
    (hg : g.SmoothMetricOn r t) (hz : g.volumeMeasure s = 0) :
    h.volumeMeasure (f '' s) = 0 :=
  Density.volume_ac _ (Density.ref_image_null hdim rfl hf ((hg.volumeMeasure_null_iff_ref hdim hm hst).mp hz))

lemma volumeMeasure_image_null_haar [MeasurableSpace E] [BorelSpace E]
    (h : Riemannian Y) {s : Set E} {f : E → Y} {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : SmoothOn 1 f s) (hz : μ s = 0) :
    h.volumeMeasure (f '' s) = 0 :=
  Density.volume_ac _ (Density.ref_image_null_haar hdim rfl hf hz)

lemma volumeMeasure_image_null_fin (h : Riemannian Y) {s : Set (D n)} {f : (D n) → Y}
    (hy : Module.finrank ℝ F = n)
    (hf : SmoothOn 1 f s) (hz : volume s = 0) :
    h.volumeMeasure (f '' s) = 0 :=
  volumeMeasure_image_null_haar h ((Module.finrank_fin_fun ℝ).trans hy.symm) hf hz

end Riemannian

end Yamabe.Manifolds

end

end

end OAI
