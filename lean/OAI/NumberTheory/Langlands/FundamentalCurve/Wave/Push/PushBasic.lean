module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LambdaLemmas

/-! Wave push: identities, composition, and integration. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push

open Function _root_.MeasureTheory TimeGroup

variable {K G H : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [Wave G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [Wave H]
    {p : K →ₜ* G} {q : G →ₜ* H}

lemma freq_comp (h : Push p) (hs : Surjective p) (σ : UDual G) :
    freq (σ.comp p hs) = freq σ := h.freq_eq _ _ (σ.char_comp _ _)

variable [BorelSpace K] [BorelSpace G]

lemma integral_comp (h : Push p) {f : TimeGroup G → ℂ} (hf : Continuous f) (hf1 : f 1 = 0) :
    ∫ z, f (map p z) ∂omega K = ∫ z, f z ∂omega G := by
  rw [← h.omega_eq]
  exact (integral_mapOffOne (map_continuous _).measurable
    hf.aestronglyMeasurable hf1).symm

lemma integrable_comp (h : Push p) {f : TimeGroup G → ℂ} (hf : Continuous f) (hf1 : f 1 = 0) :
    Integrable (f ∘ map p) (omega K) ↔ Integrable f (omega G) := by
  rw [← integrable_map_measure hf.aestronglyMeasurable
    (map_continuous _).measurable.aemeasurable, ← h.omega_eq,
    mapOffOne_eq_restrict_map (map_continuous (map p)).measurable.aemeasurable]
  exact (integrableOn_iff_integrable_of_support_subset
    (s := {1}ᶜ) (by rintro x hx (rfl : x = 1); exact hx hf1)).symm

lemma identity [T2Space G] (hf : FiniteOffOne (omega G)) : Push (.id G) where
  dist_eq _ := rfl
  omega_eq := hf.map_id
  lambda_eq := hf.lambda.map_id
  freq_eq _ _ h := congrArg (Wave.freqRaw (K := G)) (funext h)

lemma comp [BorelSpace H] [T2Space H] [IsTopologicalGroup G] [CompactSpace G]
    (hq : Push q) (hp : Push p) (hs : Surjective q) :
    Push (q.comp p) where
  dist_eq hf := (hp.dist_eq (hf.comp_map q)).trans (hq.dist_eq hf)
  omega_eq := by
    change mapOffOne (map q ∘ map p) _ = _
    rw [mapOffOne_comp (map_continuous _).measurable
      (map_continuous _).measurable (map_one _), hp.omega_eq, hq.omega_eq]
  lambda_eq := by
    change mapOffOne (map q ∘ map p) _ = _
    rw [mapOffOne_comp (map_continuous _).measurable
      (map_continuous _).measurable (map_one _), hp.lambda_eq, hq.lambda_eq]
  freq_eq ρ τ h := by
    rw [← hq.freq_comp hs τ]
    refine hp.freq_eq _ _ fun k => ?_
    rw [UDual.char_comp]
    exact h k

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push
