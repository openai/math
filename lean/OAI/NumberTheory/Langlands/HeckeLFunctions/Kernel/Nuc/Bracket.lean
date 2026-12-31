module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Gauges
import Mathlib.Analysis.Fourier.Inversion

/-!
# Time inversion gives compact-type components against trace bracket
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped FourierTransform

variable {K : Type} [Group K] [TopologicalSpace K]

structure Bracket (K : Type) [Group K] [TopologicalSpace K] where
  B (ρ : UDual K) : Op ρ →L[ℂ] Op ρ →L[ℂ] ℂ
  bound (ρ H T) : ‖T‖ ≤ 1 → ‖B ρ H T‖ₑ ≤ eTraceNorm H

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {f : TimeGroup K → ℂ}

private lemma View.inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {P : K → E} {X A} (h : View P X A) (B : E →L[ℂ] E →L[ℂ] ℂ)
    (hf : Test f) (hi : Integrable (A f)) (z : TimeGroup K) :
    Integrable (fun t => B (A f t) (X t z)) ∧
    (∫ t, B (A f t) (X t z)) = B (pane P f z.1.toAdd) (P z.2) := by
  let x := Energy.x z
  let F (t : ℝ) := Energy.cis (t * x) • A f t
  have inv : 𝓕⁻ (A f) = pane P f := by
    rw [h.ft hf] at hi ⊢
    exact (continuous_pane h.cp hf).fourierInv_fourier_eq (integrable_pane h.cp hf) hi
  have val : (∫ t, F t) = pane P f x := by
    rw [← inv, Real.fourierInv_eq]
    simp [F, Energy.cis, Circle.smul_def, mul_comm]
  have iF : Integrable F := by
    have : Continuous Energy.cis := continuous_subtype_val.comp Real.continuous_fourierChar
    refine hi.mono ?_ ?_
    · exact ((this.comp (continuous_id.mul continuous_const)).smul
        (h.cont hf)).aestronglyMeasurable
    · simp [F, norm_smul, Energy.cis]
  let L := B.flip (P z.2)
  simp_rw [show ∀ t, B (A f t) (X t z) = L (F t) from
    fun t => by rw [h.x_eq]; simp [L,F,x]]
  rw [L.integral_comp_comm iF, val]
  exact ⟨L.integrable_comp iF, rfl⟩

namespace Bracket

variable (R : Bracket K)

def term (f : TimeGroup K → ℂ) (ρ : UDual K) (t) (z) :=
  R.B ρ (transform f ρ t) (xi ρ t z)

def part (f : TimeGroup K → ℂ) (ρ : UDual K) (z : TimeGroup K) :=
  R.B ρ (pane (compactOp ρ) f z.1.toAdd) (compactOp ρ z.2)

lemma enorm_term_le (ρ t z) : ‖R.term f ρ t z‖ₑ ≤ fee f ρ t :=
  R.bound _ _ _ (norm_xi_le ..)

lemma continuous_part (hf : Test f) (ρ) : Continuous (R.part f ρ) :=
  ((R.B ρ).continuous.comp ((continuous_pane (continuous_compactOp ρ) hf).comp
    (by fun_prop))).clm_apply ((continuous_compactOp ρ).comp continuous_snd)

lemma continuous_term (hf : Test f) (ρ) :
    Continuous (Function.uncurry (R.term f ρ)) :=
  ((R.B ρ).continuous.comp (((transform_view ρ).cont hf).comp continuous_fst)).clm_apply
    (continuous_xi_joint ρ)

/-- Continuous compact functions have the sum formula if the compact-type
components are summably bounded. -/
def Complete : Prop :=
  ∀ f, Test f → ∀ c : UDual K → ℝ≥0∞, (∑' ρ, c ρ) < ⊤ →
  (∀ ρ z, ‖ρ.dim * R.part f ρ z‖ₑ ≤ c ρ) →
  ∀ z, HasSum (fun ρ => ρ.dim * R.part f ρ z) (f z)

end Bracket

variable [Wave K]

structure Light (f : TimeGroup K → ℂ) : Prop where
  test : Test f
  finite : weightedGauge K f < ⊤
  one (ρ : UDual K) (t : ℝ) : 1 ≤ weight ρ t

lemma Light.fee (h : Light f) (ρ) :
    (∫⁻ t, fee f ρ t) ≤ modePrice f ρ :=
  lintegral_mono fun t => le_mul_of_one_le_left'
    (by rw [← ENNReal.coe_one]; exact ENNReal.coe_le_coe.mpr (h.one ρ t))

lemma Light.price (h : Light f) (ρ) : modePrice f ρ < ⊤ := calc
  _ ≤ (ρ.dim : ℝ≥0∞) * modePrice f ρ := le_mul_of_one_le_left' (by exact_mod_cast dim_pos ρ)
  _ ≤ weightedGauge K f := by rw [weightedGauge_eq]; exact ENNReal.le_tsum (f := fun ρ => (ρ.dim : ℝ≥0∞) * modePrice f ρ) ρ
  _ < ⊤ := h.finite

lemma Light.int (h : Light f) (ρ) : Integrable (transform f ρ) := by
  refine ⟨((transform_view ρ).cont h.test).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  exact (lintegral_mono fun _ => enorm_le_eTraceNorm _).trans_lt ((h.fee ρ).trans_lt (h.price ρ))

namespace Bracket

variable (R : Bracket K)

lemma inverse (h : Light f) (ρ z) :
    Integrable (fun t => R.term f ρ t z) ∧
    (∫ t, R.term f ρ t z) = R.part f ρ z :=
  (transform_view ρ).inverse (R.B ρ) h.test (h.int ρ) z

lemma part_le (h : Light f) (ρ z) :
    ‖ρ.dim * R.part f ρ z‖ₑ ≤ ρ.dim * modePrice f ρ := by
  rw [← (R.inverse h ρ z).2, enorm_mul, ← ofReal_norm (ρ.dim : ℂ),
    Complex.norm_natCast, ENNReal.ofReal_natCast]
  exact mul_le_mul_right
    ((enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun _ => R.enorm_term_le ..).trans
      (h.fee ρ))) _

lemma sum (c : R.Complete) (h : Light f) (z) :
    HasSum (fun ρ => ρ.dim * R.part f ρ z) (f z) :=
  c f h.test _ (by rw [← weightedGauge_eq]; exact h.finite) (R.part_le h) z

lemma eval (c : R.Complete) (one : ∀ ρ : UDual K, ∀ t, 1 ≤ weight ρ t)
    (hf : Test f) (z) : ‖f z‖ₑ ≤ weightedGauge K f := by
  rcases eq_top_or_lt_top (weightedGauge K f) with h|h
  · rw [h]; exact le_top
  have l : Light f := ⟨hf,h,one⟩
  rw [← (R.sum c l z).tsum_eq, weightedGauge_eq]
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun ρ => R.part_le l ρ z)

end Bracket

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
