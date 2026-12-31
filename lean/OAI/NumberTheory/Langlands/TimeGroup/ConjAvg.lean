module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.MeasureTheory.Langlands.MapOrZero

/-!
# Conjugacy average of a measure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Conjugacy average. As in the release, the result is zero if the averaging map is
not a.e. measurable for the product measure. The integral formula below uses second
countability to establish measurability. -/
def conjAvg (μ : Measure (TimeGroup G)) : Measure (TimeGroup G) :=
  mapOrZero (fun p => (1,p.2) * p.1 * (1,p.2)⁻¹) (μ.prod (haarProb G))

variable [SecondCountableTopology G] (μ : Measure (TimeGroup G))

lemma conjAvg_eq_map :
    conjAvg μ = (μ.prod (haarProb G)).map (fun p ↦ (1,p.2) * p.1 * (1,p.2)⁻¹) := by
  rw [conjAvg, mapOrZero_eq_map (by fun_prop)]

lemma lintegral_conjAvg {f : TimeGroup G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(conjAvg μ) =
      ∫⁻ x, ∫⁻ g, f ((1,g) * x * (1,g)⁻¹) ∂haarProb G ∂μ := by
  rw [conjAvg_eq_map, lintegral_map hf (by fun_prop), lintegral_prod]
  exact (hf.comp (by fun_prop)).aemeasurable

lemma lintegral_conjAvg_tilt [SFinite μ] {f : TimeGroup G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(conjAvg μ) =
      ∫⁻ g, ∫⁻ x, f ((1,g) * x * (1,g)⁻¹) ∂μ ∂haarProb G := by
  rw [lintegral_conjAvg μ hf, lintegral_lintegral_swap]
  exact (hf.comp (by fun_prop)).aemeasurable

lemma lintegral_conjAvg_class {f : TimeGroup G → ℝ≥0∞} (hf : Measurable f)
    (hc : ∀ z x, f (z*x*z⁻¹) = f x) :
    ∫⁻ x, f x ∂(conjAvg μ) = ∫⁻ x, f x ∂μ := by
  simp only [lintegral_conjAvg μ hf, hc]
  simp

lemma map_conj_conjAvg (z : TimeGroup G) :
    (conjAvg μ).map (fun x => z*x*z⁻¹) = conjAvg μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_conjAvg μ (by fun_prop), lintegral_conjAvg μ hf]
  refine lintegral_congr fun x => Eq.trans ?_
    (lintegral_mul_left_eq_self (fun g => f ((1,g)*x*(1,g)⁻¹)) z.2)
  refine lintegral_congr fun g => congrArg f ?_
  ext
  · simp [mul_comm z.1]
  · simp [mul_assoc]

lemma conjAvg_map_conj (z : TimeGroup G) :
    conjAvg (μ.map (fun x => z*x*z⁻¹)) = conjAvg μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_conjAvg _ hf, lintegral_conjAvg μ hf, lintegral_map _ (by fun_prop)]
  · refine lintegral_congr fun x => Eq.trans ?_
      (lintegral_mul_right_eq_self (fun g => f ((1,g)*x*(1,g)⁻¹)) z.2)
    refine lintegral_congr fun g => congrArg f ?_
    ext
    · simp [mul_comm z.1]
    · simp [mul_assoc]
  · fun_prop

lemma conjAvg_eq [SFinite μ] (hi : ∀ z, μ.map (fun x => z*x*z⁻¹) = μ) :
    conjAvg μ = μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h z : ∫⁻ x, f (z*x*z⁻¹) ∂μ = ∫⁻ x, f x ∂μ := by
    rw [← lintegral_map hf (by fun_prop), hi]
  simp only [lintegral_conjAvg_tilt μ hf, h]
  simp

lemma conjAvg_apply [SFinite μ] {s} (hs : MeasurableSet s) :
    conjAvg μ s = ∫⁻ g, μ ((fun x => (1,g)*x*(1,g)⁻¹) ⁻¹' s) ∂haarProb G := by
  rw [← lintegral_indicator_one hs, lintegral_conjAvg_tilt μ (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [← lintegral_map (by fun_prop) (by fun_prop), lintegral_indicator_one hs,
    Measure.map_apply (by fun_prop) hs]

variable [T2Space G]

lemma finite_conjAvg (h : FiniteOffOne μ) : FiniteOffOne (conjAvg μ) := by
  have := h.sigmaFinite
  constructor
  · rw [conjAvg_apply μ (measurableSet_singleton _)]
    have e (z : TimeGroup G) : (fun x => z*x*z⁻¹) ⁻¹' {1} = {1} := by
      ext x; simp [mul_inv_eq_one]
    simp only [e, h.zero, lintegral_zero]
  · intro s hs h1
    rw [conjAvg_apply μ hs.measurableSet]
    let S := (fun p : TimeGroup G × G => (1,p.2)⁻¹ * p.1 * (1,p.2)) '' (s ×ˢ univ)
    have hS : IsCompact S := (hs.prod isCompact_univ).image (by fun_prop)
    have hS1 : 1 ∉ S := by
      rintro ⟨⟨x,g⟩,hx,e⟩
      change (1,g)⁻¹*x*(1,g) = 1 at e
      have : x = 1 := by
        apply mul_left_cancel (a := (1,g)⁻¹)
        apply mul_right_cancel (b := (1,g))
        rw [e, mul_one, inv_mul_cancel]
      subst x
      exact h1 hx.1
    apply lt_of_le_of_lt _ (h.lt_top hS hS1)
    refine le_trans ?_ (show (∫⁻ _g, μ S ∂haarProb G) ≤ μ S by simp)
    refine lintegral_mono (fun g => measure_mono (fun x hx =>
      ⟨(_,g),⟨hx,trivial⟩, ?_⟩))
    change (1,g)⁻¹ * ((1,g)*x*(1,g)⁻¹) * (1,g) = x
    rw [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.TimeGroup
