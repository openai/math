module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.WaveTower
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push.PushBasic
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.TimeGroup.LiftMeasure
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.CylExtend

/-! Basic laws of glued waves. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open MeasureTheory.Langlands

open Function _root_.MeasureTheory TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [V : ∀ q : LieQuotient K, Wave q.G]
    [w : Wave K]

lemma Glues.map_symm [SecondCountableTopology K] (h : Glues V w)
    {f : TimeGroup K → TimeGroup K} (hf : Continuous f) (h1 : ∀ z, f z = 1 ↔ z = 1)
    (he : ∀ q : LieQuotient K, ∃ g : TimeGroup q.G → TimeGroup q.G,
      Continuous g ∧ g 1 = 1 ∧
      (∀ z, map q.proj (f z) = g (map q.proj z)) ∧ (omega q.G).map g = omega q.G) :
    (omega K).map f = omega K := by
  have hz : ((omega K).map f) {1} = 0 := by
    rw [Measure.map_apply hf.measurable (measurableSet_singleton _),
      show f ⁻¹' {1} = {1} from Set.ext h1]
    exact h.finite.zero
  refine (measure_ext_proj h.finite hz fun q => ?_).symm
  let p := map q.proj
  obtain ⟨g, cg, hg1, e, hg⟩ := he q
  have hp := (map_continuous p).measurable
  calc
    _ = mapOffOne g (mapOffOne p (omega K)) := by
      dsimp only [p]
      rw [(h.push q).omega_eq, mapOffOne_eq_restrict_map cg.measurable.aemeasurable, hg]
      rw [← (h.push q).omega_eq, mapOffOne_eq_restrict_map hp.aemeasurable, Measure.restrict_restrict
        (MeasurableSet.singleton _).compl, Set.inter_self]
    _ = mapOffOne (g ∘ p) _ := (mapOffOne_comp hp cg.measurable hg1 _).symm
    _ = _ := by
      rw [show g ∘ p = p ∘ f from (funext e).symm,
        mapOffOne_eq_restrict_map (hp.comp hf.measurable).aemeasurable,
        mapOffOne_eq_restrict_map hp.aemeasurable, Measure.map_map hp hf.measurable]

omit [MeasurableSpace K] [BorelSpace K] [T2Space K] V w in
public lemma desc_test {f : TimeGroup K → ℂ} (hf : CylTest f) :
    ∀ᶠ q : LieQuotient K in Filter.atTop,
      ∃ u, CylTest u ∧ f = u ∘ map q.proj :=
  hf.eventually.mono fun _ ⟨u, hu, e⟩ => ⟨u, cylTest_iff.mpr hu, e⟩

omit [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] V w in
lemma desc_smooth {f : TimeGroup K → ℂ} (hf : CylSmooth f) :
    ∀ᶠ q : LieQuotient K in Filter.atTop,
      ∃ u, CylSmooth u ∧ f = u ∘ map q.proj :=
  hf.eventually.mono fun _ ⟨u, hu, e⟩ => ⟨u, cylSmooth_iff.mpr hu, e⟩

omit [T2Space K] in
public theorem Glues.off (h : Glues V w)
    (b : ∀ q : LieQuotient K, Basic (L q.G) (omega q.G))
    {f : TimeGroup K → ℂ} (hf : CylTest f) (ho : 1 ∉ tsupport f) :
    L K f = ∫ z, f z ∂omega K := by
  obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
  rw [tsupport_proj, Set.mem_preimage, map_one] at ho
  rw [(h.push q).dist_eq hu, (b q).eq_integral hu ho]
  exact ((h.push q).integral_comp hu.continuous
    (image_eq_zero_of_notMem_tsupport ho)).symm

public theorem Glues.basic [SecondCountableTopology K] (h : Glues V w)
    (b : ∀ q : LieQuotient K, Basic (L q.G) (omega q.G)) :
    Basic (L K) (omega K) where
  add hf hg := by
    obtain ⟨q, ⟨u, hu, rfl⟩, v, hv, rfl⟩ := ((desc_test hf).and (desc_test hg)).exists
    rw [(h.push q).dist_eq hu, (h.push q).dist_eq hv, ← (b q).add hu hv]
    exact (h.push q).dist_eq (hu.add hv)
  smul c _ hf := by
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    rw [(h.push q).dist_eq hu, ← (b q).smul c hu]
    exact (h.push q).dist_eq (hu.const_smul c)
  real hf := by
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    rw [(h.push q).dist_eq hu, ← (b q).real hu]
    exact (h.push q).dist_eq hu.conj
  central a _ hf := by
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    let c := map q.proj a
    rw [(h.push q).dist_eq hu, ← (b q).central c hu]
    simp only [comp_apply, map_mul, map_inv]
    exact (h.push q).dist_eq ((hu.comp_mul_right c⁻¹).comp_mul_left c)
  inversion hf := by
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    rw [(h.push q).dist_eq hu, ← (b q).inversion hu]
    simp only [comp_apply, map_inv]
    exact (h.push q).dist_eq hu.comp_inv
  finite := h.finite
  map_inv := by
    rw [mapOrZero_eq_map continuous_inv.measurable.aemeasurable]
    exact h.map_symm continuous_inv (by simp)
      fun q => ⟨_, continuous_inv, inv_one, by simp, (b q).map_inv_eq⟩
  map_conj a := by
    rw [mapOrZero_eq_map (by fun_prop)]
    refine h.map_symm (by fun_prop) ?_ fun q =>
      ⟨_, by fun_prop, by simp, by simp, (b q).map_conj_eq (map q.proj a)⟩
    simp [mul_inv_eq_one]
  eq_integral := h.off b
  integrable hf hs h1 := by
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    simp only [comp_apply, map_one] at h1
    rw [(h.push q).integrable_comp hu.continuous h1]
    refine (b q).integrable hu (fun z => ?_) h1
    obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective z
    simpa using hs x
  integrable_prod hf hg hf1 hg1 := by
    obtain ⟨q, ⟨u, hu, rfl⟩, v, hv, rfl⟩ := ((desc_test hf).and (desc_smooth hg)).exists
    simp only [comp_apply, map_one] at hf1 hg1
    exact ((h.push q).integrable_comp (hu.mul_right hv).continuous (by simp [hf1])).mpr
      ((b q).integrable_prod hu hv hf1 hg1)
  eq_integral_prod hf hg hk hf1 hg1 hk1 := by
    obtain ⟨q, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, t, ht, rfl⟩ :=
      ((desc_test hf).and ((desc_smooth hg).and (desc_smooth hk))).exists
    simp only [comp_apply, map_one] at hf1 hg1 hk1
    have hprod := (hu.mul_right hv).mul_right ht
    exact ((h.push q).dist_eq hprod).trans
      (((b q).eq_integral_prod hu hv ht hf1 hg1 hk1).trans
        ((h.push q).integral_comp hprod.continuous (by simp [hf1])).symm)

omit [T2Space K] in
public theorem Glues.noDiffusion (h : Glues V w) (b : ∀ q : LieQuotient K, NoDiffusion q.G) :
    NoDiffusion K where
  law := by
    intro f hf hs h1
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    simp only [comp_apply, map_one] at h1
    rw [(h.push q).dist_eq hu]
    refine ((b q).law hu (fun z => ?_) h1).trans
      ((h.push q).integral_comp hu.continuous h1).symm
    obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective z
    simpa using hs x

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
