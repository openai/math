module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Bracket
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ExtensionAPI

/-!
# Diagonal bound from mean defect bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

namespace Bracket

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
  [Wave K]
  (R : Bracket K)

abbrev nearOmega (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K] :=
  (Wave.omega K).restrict (Energy.near K)

def MeanBound (C : ℝ≥0) : Prop :=
  ∀ ρ t H, (∫⁻ z, ‖R.B ρ H (xi ρ t z - xi ρ t 1)‖ₑ ∂nearOmega K) ≤
    C * ((weight ρ t : ℝ≥0∞) * eTraceNorm H)

variable {f : TimeGroup K → ℂ} {C : ℝ≥0}

lemma part_change (h : Light f) (ρ z) :
    ‖R.part f ρ z - R.part f ρ 1‖ₑ ≤
      ∫⁻ t, ‖R.term f ρ t z - R.term f ρ t 1‖ₑ := by
  rw [← (R.inverse h ρ z).2, ← (R.inverse h ρ 1).2,
    ← integral_sub (R.inverse h ρ z).1 (R.inverse h ρ 1).1]
  exact enorm_integral_le_lintegral_enorm _

variable [SFinite (Wave.omega K)]

lemma change_budget (b : R.MeanBound C) (h : Light f) (ρ) :
    (∫⁻ z, ‖R.part f ρ z - R.part f ρ 1‖ₑ ∂nearOmega K) ≤
      C * modePrice f ρ := by
  refine (lintegral_mono (R.part_change h ρ)).trans ?_
  rw [lintegral_lintegral_swap, modePrice, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  · apply lintegral_mono
    intro t
    dsimp only
    simp_rw [term, ← map_sub]
    exact b _ _ _
  · apply Continuous.aemeasurable
    exact (((R.continuous_term h.test ρ).comp continuous_swap).sub
      ((R.continuous_term h.test ρ).comp (continuous_snd.prodMk continuous_const))).enorm

private lemma summable_budget {ι X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} {g : ι → X → ℂ} (sum : ∀ x, HasSum (fun i => g i x) (f x))
    (me : ∀ i, Measurable (g i))
    {p : ι → ℝ≥0∞} (fin : (∑' i, p i) < ⊤)
    (supp : ∀ i, p i = 0 → ∀ x, g i x = 0)
    (bound : ∀ i, (∫⁻ x, ‖g i x‖ₑ ∂μ) ≤ C * p i) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ C * ∑' i, p i := by
  let s := Function.support p
  have : Countable s := (Summable.countable_support_ennreal fin.ne).to_subtype
  have w (x) : ‖f x‖ₑ ≤ ∑' i : s, ‖g i x‖ₑ := by
    rw [← (sum x).tsum_eq]
    rw [← tsum_subtype_eq_of_support_subset (s := s)]
    · exact enorm_tsum_le_tsum_enorm
    · exact fun i hi e => hi (supp i e x)
  refine (lintegral_mono w).trans ?_
  rw [lintegral_tsum (fun i : s => (me i).enorm.aemeasurable),
    ← tsum_subtype_eq_of_support_subset (f := p) (s := s) (by exact fun _ hi => hi),
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => bound i)

theorem change_le (c : R.Complete) (b : R.MeanBound C) (h : Light f) :
    (∫⁻ z, ‖f z - f 1‖ₑ ∂nearOmega K) ≤ C * weightedGauge K f := by
  rw [weightedGauge_eq]
  apply summable_budget
    (f := fun z => f z - f 1)
    (g := fun ρ z => (ρ.dim : ℂ) * R.part f ρ z - ρ.dim * R.part f ρ 1)
  · exact fun z => (R.sum c h z).sub (R.sum c h 1)
  · exact fun ρ => ((continuous_const.mul (R.continuous_part h.test ρ)).sub
      continuous_const).measurable
  · rw [← weightedGauge_eq]; exact h.finite
  · intro ρ e z
    have g (z) : (ρ.dim : ℂ) * R.part f ρ z = 0 :=
      enorm_eq_zero.mp (le_zero_iff.mp ((R.part_le h ρ z).trans_eq e))
    rw [g,g,sub_self]
  · intro ρ
    simp_rw [← mul_sub, enorm_mul, ← ofReal_norm (ρ.dim : ℂ),
      Complex.norm_natCast, ENNReal.ofReal_natCast]
    rw [lintegral_const_mul' _ _ (by simp), mul_left_comm (C : ℝ≥0∞)]
    exact mul_le_mul_right (R.change_budget b h ρ) _

theorem diagonal (c : R.Complete) (b : R.MeanBound C)
    (one : ∀ ρ : UDual K, ∀ t, 1 ≤ weight ρ t) :
    DiagonalBound (weightedGauge K) := by
  intro _
  refine ⟨C + 1, fun f hf _ => ?_⟩
  rcases eq_top_or_lt_top (weightedGauge K f) with h|h
  · rw [h, ENNReal.mul_top (by positivity)]
    exact le_top
  · rw [ENNReal.coe_add]
    exact (R.change_le c b ⟨hf,h,one⟩).trans (mul_le_mul_left le_self_add _)

end Bracket
end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
