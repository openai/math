module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-! The "fee" charged by a measure: the nonnegative integral of a profile, possibly infinite. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter _root_.MeasureTheory Set
open scoped ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
  (A B : Profile G) (μ : Measure (TimeGroup G))

def fee : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (A x) ∂μ

@[simp] lemma fee_zero : fee 0 μ = 0 := by simp [fee]

lemma fee_add : (A+B).fee μ = A.fee μ + B.fee μ := by
  simp only [fee, add_apply, ENNReal.ofReal_add (A.nonneg _) (B.nonneg _)]
  rw [lintegral_add_left A.measurable.ennreal_ofReal]

lemma fee_smul (c : ℝ≥0) : (c • A).fee μ = c * A.fee μ := by
  simp only [fee, smul_apply, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [lintegral_const_mul _ A.measurable.ennreal_ofReal]

lemma fee_mono_ae {μ : Measure (TimeGroup G)} {A B : Profile G}
    (h : A.toFun ≤ᵐ[μ] B.toFun) : A.fee μ ≤ B.fee μ :=
  lintegral_mono_ae (h.mono fun _ => ENNReal.ofReal_le_ofReal)

lemma fee_mono {A B : Profile G} (h : A ≤ B) : A.fee μ ≤ B.fee μ :=
  fee_mono_ae (.of_forall h)

lemma fee_strip {s : Set (TimeGroup G)} (hs hc) (c : ℝ≥0) :
    (strip (s := s) hs hc c).fee μ = c * μ s := by
  rw [fee, coe_strip]
  change (∫⁻ x, (ENNReal.ofReal ∘ _ ) x ∂μ) = _
  rw [← indicator_comp_of_zero ENNReal.ofReal_zero]
  simp only [Function.comp_def, ENNReal.ofReal_coe_nnreal,
    lintegral_indicator hs, setLIntegral_const]

variable {μ} in
lemma fee_eq (h : Integrable A μ) : A.fee μ = ENNReal.ofReal (∫ x, A x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal h (.of_forall A.nonneg)).symm

variable {μ} in
lemma integrable_iff_fee : Integrable A μ ↔ A.fee μ < ∞ :=
  (and_iff_right A.measurable.aestronglyMeasurable).trans
    (hasFiniteIntegral_iff_ofReal (.of_forall A.nonneg))

lemma fee_kappa [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] :
    A.fee (TimeGroup.kappa G) = ENNReal.ofReal A.mass :=
  fee_eq A A.integrable

end OAI.NumberTheory.Langlands.Profile
