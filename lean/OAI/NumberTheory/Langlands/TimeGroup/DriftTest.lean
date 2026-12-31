module

public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Skew
import OAI.NumberTheory.Langlands.Cyl
import OAI.LieTheory.Langlands.Prod

/-!
# Pulling back cylindrical tests with drift
-/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup K] [CompactSpace K]
  {φ : TimeGroup K →ₜ* TimeGroup H} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma CylSmooth.driftPull {f : TimeGroup H → E} (hf : CylSmooth f) (h : TimePreserving φ) :
    CylSmooth (f ∘ φ) := by
  obtain ⟨q, g, hg, rfl⟩ := hf
  let p := (map q.proj).comp φ
  let r := LieQuotient.ofHom (compactPart p)
  have hp : TimePreserving p := (TimePreserving.map _).comp h
  have hr : compactKer (map r.proj) ≤ compactKer p := by
    rw [compactKer_map, LieQuotient.ker_proj]
    exact le_rfl
  obtain ⟨ψ, -, he⟩ := ((TimePreserving.map r.proj).factor_iff
    (map_surjective r.proj_surjective) hp).mpr hr
  refine ⟨r, _, hg.comp_hom ψ, ?_⟩
  change g ∘ p = _
  rw [← he]
  rfl

lemma CylTest.driftPull [T2Space H] {f : TimeGroup H → E} (hf : CylTest f)
    (h : TimePreserving φ) : CylTest (f ∘ φ) :=
  ⟨hf.cylSmooth.driftPull h, .of_support_subset_isCompact
    (h.isProperMap.isCompact_preimage hf.hasCompactSupport) (fun _ hx => subset_tsupport f hx)⟩

lemma TimePreserving.drift_volume [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H] [BorelSpace H]
    (h : TimePreserving φ) (hs : Function.Surjective φ) :
    MeasurePreserving φ (kappa K) (kappa H) := by
  have m : Measurable φ := φ.continuous.measurable
  refine ⟨m, ?_⟩
  ext s ms
  rw [Measure.map_apply m ms, kappa, kappa, Measure.prod_apply ms, Measure.prod_apply (m ms)]
  apply lintegral_congr
  intro t
  let d := (drift φ t * ·) ∘ compactPart φ
  have hd : MeasurePreserving d (haarProb K) (haarProb H) :=
    (measurePreserving_mul_left _ _).comp (haarProb_preserving _ (h.compactPart_surjective hs))
  have he : φ ∘ Prod.mk t = Prod.mk t ∘ d :=
    funext fun x => Prod.ext (h.fst _) (snd_eq_drift_mul _ _)
  rw [← Set.preimage_comp, he, Set.preimage_comp]
  exact hd.measure_preimage (measurable_prodMk_left ms).nullMeasurableSet

end OAI.NumberTheory.Langlands.TimeGroup
