module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Seed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Develop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Heavy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OriginCompletion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGrowth
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.InvertsTest
import OAI.NumberTheory.Langlands.Beta

/-!
# Completing the mode spectral pair
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}

-- Directly adapts SkyFinish.int_density, pair_mode

def R (i : Mode L) := spectralResidual s.S i.offset (s.coeff i)

private lemma int_density {u : ℝ → ℝ} (hm : Measurable u)
    (h : ∃ C : ℝ, ∀ t, |u t| ≤ C * Real.log (2 + |t|)) :
    Integrable (fun t ↦ (1+t^2)⁻¹ * |u t|) := by
  obtain ⟨C,hC⟩ := h
  have g : Integrable (fun t ↦ (1+t^2)⁻¹) (weightMeasure volume (fun t ↦ |u t|)) := by
    apply integrable_of_power_decay (C := 2) (by fun_prop)
      ((hasUnitBound_weight_log _ hC).integrable_neg_rpow_log (p := (2:ℕ)) (by norm_num))
    intro t
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_abs t,sq_nonneg (1-|t|)]
  simpa only [Real.norm_eq_abs,smul_eq_mul,mul_comm] using
    (integrable_weightMeasure hm.norm (fun t ↦ abs_nonneg (u t))).mp g

theorem image (i : Mode L) :
    IsSpectralPair s.S i.offset (s.coeff i) (s.M i) (s.R i) ∧
      ∃ b, HasBetaVariation s.S b (s.R i) := by
  obtain ⟨b,k⟩ := s.develop i
  let u t := -2 * (betaOsc s.S b t).re
  have uz : u 0 = 0 := by simp [u]
  have v : HasBetaVariation s.S b u :=
    ⟨s.sparse,k.measurable,k.bound,
      fun _ ↦ by rw [uz]; unfold u; ring⟩
  have hm := v.smooth.continuous.measurable
  have fill : FillsPositive s.S i.offset (s.coeff i) (s.M i) u := by
    refine ⟨hm,s.tail i,int_density hm v.log_bound,?_,?_⟩
    · exact fun hf hc ↦ ⟨integrable_angFT_of_hasCompactSupport hf hc,
        (inversion_of_variation v.sparse v.measurable v.bound v.eq (inverts_test hf hc)).1⟩
    · intro f hf hc δ hp gap
      have e : (∫ x, f (-x) * conj (b x) ∂betaMeasure s.S) = 0 :=
        integral_eq_zero_of_ae ((betaMeasure_ae_pos s.S).mono fun x hx ↦
          mul_eq_zero_of_left (gap _ (by linarith)) _)
      rw [(inversion_of_variation v.sparse v.measurable v.bound v.eq (inverts_test hf hc)).2,
        gap 0 hp.le]
      simp only [mul_zero, sub_zero,e]
      rw [← k.eq hf hc hp gap]
      unfold echoAt
      rw [zero_sub,mul_neg,mul_sub,mul_div_cancel₀ _ (by simp [Real.pi_ne_zero])]
      ring
  obtain ⟨c,hc⟩ := fill.completion
  have v' : HasBetaVariation s.S b (fun t ↦ c + u t) :=
    ⟨v.sparse,v.measurable,v.bound,fun t ↦ by rw [v.eq t]; ring⟩
  have p : IsSpectralPair _ _ _ _ _ :=
    ⟨hc,hc.growth v'.log_bound, s.discrete i,v'.smooth,v'.log_bound⟩
  rw [R, ← p.eq_spectralResidual]
  exact ⟨p,b,v'⟩

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
