module

public import OAI.NumberTheory.Langlands.HilbRep.Flow
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage

/-!
# Integrated flow operator (P2, P3)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open MeasureTheory.Langlands Langlands

open Langlands.TimeGroup _root_.MeasureTheory

section

variable (V : HilbRep (Multiplicative ℝ))

/-- Weight in the trace integral. -/
def pulse (h : ℝ → ℂ) (x : ℝ) : ℂ := h x * Real.exp (-x / 2)

lemma continuous_pulse {h} (hh : Continuous h) : Continuous (pulse h) :=
  hh.mul (by fun_prop)

lemma hasCompactSupport_pulse {h} (hc : HasCompactSupport h) :
    HasCompactSupport (pulse h) :=
  hc.mul_right

/-- The integrated flow. -/
def integrate (h : ℝ → ℂ) : V →L[ℂ] V :=
  pointInt volume (fun x => pulse h x • V.ρ (.ofAdd x))

lemma integrable_integrate {h} (hh : Continuous h) (hc : HasCompactSupport h) (v : V) :
    Integrable (fun x => pulse h x • V.ρ (.ofAdd x) v) :=
  Continuous.integrable_of_hasCompactSupport
    ((continuous_pulse hh).smul ((V.continuous_ρ v).comp (by fun_prop)))
    (hasCompactSupport_pulse hc).smul_right

lemma integrate_apply {h} (hh : Continuous h) (hc : HasCompactSupport h) (v : V) :
    V.integrate h v = ∫ x, pulse h x • V.ρ (.ofAdd x) v :=
  pointInt_apply (T := fun x => pulse h x • V.ρ (.ofAdd x)) (V.integrable_integrate hh hc) v

end

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (V : HilbRep (TimeGroup K))

private lemma integrableCompact (v : V) :
    Integrable (fun k => V.ρ (1, k⁻¹) v) (haarProb K) :=
  Continuous.integrable_of_hasCompactSupport
    ((V.continuous_ρ v).comp (continuous_const.prodMk continuous_inv))
    (HasCompactSupport.of_compactSpace _)

/-- The projection onto compact invariants. -/
def fieldProj : V →L[ℂ] V.field :=
  (pointInt (haarProb K) (fun k => V.ρ (1, k⁻¹))).codRestrict _ (by
    intro v
    rw [pointInt_apply (V.integrableCompact), V.mem_field]
    intro j
    rw [← ContinuousLinearMap.integral_comp_comm _ (V.integrableCompact v)]
    simp_rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one]
    simpa only [mul_inv_rev, inv_inv] using
      integral_mul_right_eq_self (μ := haarProb K) (fun k => V.ρ (1, k⁻¹) v) j⁻¹)

lemma fieldProj_apply (v) :
    (V.fieldProj v).1 = ∫ k, V.ρ (1, k⁻¹) v ∂haarProb K :=
  pointInt_apply (V.integrableCompact) v

@[simp] lemma fieldProj_coe (v : V.field) : V.fieldProj v = v := by
  ext
  rw [fieldProj_apply]
  simp only [V.mem_field.mp v.2, integral_const, probReal_univ, one_smul]

/-- Pull back an integrated flow operator from the field to the cover by
compact averaging. Used in P3 §26 to identify the action of the kernel. -/
lemma timeAverage_pulse {h} (hh : Continuous h) (hc : HasCompactSupport h) :
    V.timeAverage (fun z => pulse h z.1.toAdd) =
      V.field.subtypeL ∘L V.flow.integrate h ∘L V.fieldProj := by
  let f (z : TimeGroup K) := pulse h z.1.toAdd
  have hf : Continuous f := (continuous_pulse hh).comp continuous_fst.toAdd
  have ht : IsCompact (tsupport (fun x : Multiplicative ℝ => pulse h x.toAdd)) :=
    hasCompactSupport_pulse hc
  have hc' : HasCompactSupport f :=
    .of_support_subset_isCompact (ht.prod isCompact_univ)
      (fun _ hz => ⟨subset_tsupport _ hz, Set.mem_univ _⟩)
  ext v
  rw [V.timeAverage_apply hf hc', kappa, integral_prod _ (V.integrable_timeAverage hf hc' v)]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, integrate_apply _ hh hc,
      ← ContinuousLinearMap.integral_comp_comm _ (V.flow.integrable_integrate hh hc _)]
  change _ = ∫ (x : Multiplicative ℝ), (pulse h x.toAdd • V.flow.ρ x (V.fieldProj v)).1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ k, pulse h x.toAdd • V.ρ (x, k)⁻¹ v ∂haarProb K) =
      pulse h x.toAdd • V.ρ (x⁻¹, 1) (V.fieldProj v)
  rw [fieldProj_apply, integral_smul,
    ← ContinuousLinearMap.integral_comp_comm _ (V.integrableCompact v)]
  simp only [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rfl

end OAI.NumberTheory.Langlands.HilbRep
