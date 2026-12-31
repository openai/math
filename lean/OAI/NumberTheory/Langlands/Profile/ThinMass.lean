module

public import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Average contact near a thin first profile
-/

public section
namespace OAI.NumberTheory.Langlands.Profile

open _root_.MeasureTheory Filter Function Topology TimeGroup
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  {μ : Measure (TimeGroup G)}

lemma interaction_swap [SigmaFinite μ] (A C : Profile G) :
    (∫⁻ z, ENNReal.ofReal (A.interaction C z) ∂μ) =
      ∫⁻ a, ENNReal.ofReal (A a * scale a) *
        (∫⁻ z, ENNReal.ofReal (C (a*z)) ∂μ) ∂kappa G := by
  have n (a) := mul_nonneg (A.nonneg a) (scale_pos a).le
  have g z : ENNReal.ofReal (A.interaction C z) =
      ∫⁻ a, ENNReal.ofReal (A a * scale a) * ENNReal.ofReal (C (a*z)) ∂kappa G := by
    rw [interaction, ofReal_integral_eq_lintegral_ofReal (A.integrable_interaction_row C z)
      (.of_forall fun a => mul_nonneg (n a) (C.nonneg _))]
    simp_rw [ENNReal.ofReal_mul (n _)]
  simp_rw [g]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun _ => lintegral_const_mul _
      (C.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  · exact (((A.measurable.mul continuous_scale.measurable).comp measurable_snd).ennreal_ofReal.mul
      (C.measurable.comp (measurable_snd.mul measurable_fst)).ennreal_ofReal).aemeasurable
lemma interaction_lower [SigmaFinite μ] (x : TimeGroup G) (C b : Profile G)
    (hb : ∀ z, b z = scale x * C (x*z))
    (ae : ∀ᵐ z ∂μ, ContinuousAt b z)
    (ih : Integrable b μ) {d : ℝ} (hd : d < ∫ z, b z ∂μ) :
    ∃ U ∈ 𝓝 x, ∀ A : Profile G, support A ⊆ U →
      Integrable (A.interaction C) μ →
      A.mass * d ≤ ∫ z, A.interaction C z ∂μ := by
  rcases le_or_gt d 0 with h | h
  · exact ⟨_,univ_mem,fun A _ _ => (mul_nonpos_of_nonneg_of_nonpos
      (integral_nonneg A.nonneg) h).trans (integral_nonneg (A.interaction_nonneg _))⟩
  let f a z := ENNReal.ofReal (scale a * C (a*z))
  have mf a : Measurable (f a) := (measurable_const.mul
    (C.measurable.comp (measurable_const.mul measurable_id))).ennreal_ofReal
  have below : ENNReal.ofReal d < liminf (fun a => ∫⁻ z, f a z ∂μ) (𝓝 x) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (h.trans hd) |>.mpr hd).trans_le ?_
    rw [ofReal_integral_eq_lintegral_ofReal ih (.of_forall b.nonneg)]
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le mf)
    filter_upwards [ae] with z hz
    have t : Tendsto (fun a => b (x⁻¹ * (a*z))) (𝓝 x) (𝓝 (b z)) :=
      hz.tendsto.comp (by simpa using
        (show Continuous (fun a => x⁻¹ * (a*z)) from by fun_prop).tendsto x)
    have u := t.div_const (scale x)
    simp_rw [hb, mul_inv_cancel_left, mul_div_cancel_left₀ _ (scale_pos x).ne'] at u
    rw [hb z]
    exact (ENNReal.tendsto_ofReal ((continuous_scale.tendsto x).mul u)).liminf_eq.ge
  refine ⟨_,eventually_lt_of_lt_liminf below,?_⟩
  intro A ha i
  have m₀ := integral_nonneg (μ := μ) (f := A.interaction C) (A.interaction_nonneg C)
  apply (ENNReal.ofReal_le_ofReal_iff m₀).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall (A.interaction_nonneg C)),
    interaction_swap, mass, ← integral_mul_const,
    ofReal_integral_eq_lintegral_ofReal (A.integrable.mul_const d)
      (.of_forall fun a => mul_nonneg (A.nonneg a) h.le)]
  apply lintegral_mono
  intro a
  dsimp only
  rw [ENNReal.ofReal_mul (A.nonneg a), ENNReal.ofReal_mul (A.nonneg a), mul_assoc]
  by_cases e : A a = 0
  · simp [e]
  gcongr
  refine le_trans (le_of_lt (ha e)) ?_
  simp_rw [f, ENNReal.ofReal_mul (scale_pos _).le]
  exact (lintegral_const_mul _
    (C.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal).le

end OAI.NumberTheory.Langlands.Profile
