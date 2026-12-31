module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Cycle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Spectral
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Weak high-weight sample asymptotic
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open Analysis.Langlands
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped ContDiff Real FourierTransform

private def twist (h : ℝ → ℂ) (t x : ℝ) :=
  timeChar (-warp t) (Multiplicative.ofAdd x) * h x

private lemma ang_twist (h : ℝ → ℂ) (t τ : ℝ) :
    angFT (twist h t) τ = 𝓕 h (warp.symm τ - t) := by
  rw [angFT_eq_integral, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext1 x
  simp only [smul_eq_mul, twist, timeChar_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [show Multiplicative.toAdd (Multiplicative.ofAdd x) = x from rfl]
  nth_rw 1 [← warp_symm_mul τ]
  rw [warp_apply]
  push_cast
  ring

private lemma twist_smooth {h} (hc : ContDiff ℝ ∞ h) (t) :
    ContDiff ℝ ∞ (twist h t) := by
  unfold twist
  simp_rw [timeChar_apply]
  change ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (_ * (x : ℂ)) * h x)
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul hc

private lemma twist_compact {h} (hc : HasCompactSupport (h : ℝ → ℂ)) (t) :
    HasCompactSupport (twist h t) := hc.mul_left

variable {K : Type} [Group K] [TopologicalSpace K]
  (ρ : UDual K)

private def probe (ρ : UDual K) (h : ℝ → ℂ) (t x : ℝ) :=
  (ρ.dim : ℂ)⁻¹ * twist h t x

private lemma hd : (1 : FRep ℂ K).homDim ρ.rep ≤ 1 := by
  by_cases h : (1 : FRep ℂ K).Iso ρ.rep
  · rw [FRep.Iso.homDim (.refl _) h.symm, (FRep.simple_one (k := ℂ)).homDim_self]
  rw [FRep.simple_one.homDim_zero ρ.simple h]
  exact Nat.zero_le _

private def cost (h : ℝ → ℂ) (s : ℂ) : ℝ :=
  ∫ x : ℝ, Real.exp (s.re * x) * ‖h x‖

private lemma probe_le (h : ℝ → ℂ) (t : ℝ) (s : ℂ) :
    ‖laplace (probe ρ h t) s‖ ≤ cost h s := by
  unfold probe
  rw [laplace_const_mul, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans ?_
  · exact_mod_cast dim_pos ρ
  simpa [twist, cost] using norm_laplace_le (twist h t) s

variable [MeasurableSpace K] [Wave K]

private lemma transformed (h : ℝ → ℂ) (t : ℝ) :
    (∫ u, 𝓕 h (u - t) ∂(samples ρ)) =
      ∫ τ, angFT (probe ρ h t) τ ∂(Wave.freq ρ) := by
  rw [samples, integral_smul_nnreal_measure, warp.symm.measurableEmbedding.integral_map]
  unfold probe
  simp_rw [angFT_const_mul, ang_twist]
  rw [integral_const_mul, NNReal.smul_def, Complex.real_smul]
  simp

private lemma loc (h : FrequencyBound (Wave.freq ρ)) :
    IsLocallyFiniteMeasure (samples ρ) := by
  unfold samples
  have := h.isLocallyFiniteMeasure
  have := Measure.IsFiniteMeasureOnCompacts.map (Wave.freq ρ) warp.symm
  infer_instance

public theorem weak (s : Wave.Spectral (Wave.L K) Wave.freq) (e : Energy.Estimates K)
    (g : ∀ ρ : UDual K, ∀ t, Energy.Good (char ρ t)) :
    Sampling.Weak (weight (K := K)) samples where
  locally ρ := loc ρ (s.bound ρ)
  int {h} hc hs ρ t := by
    apply Integrable.smul_measure_nnreal
    rw [warp.symm.measurableEmbedding.integrable_map_iff]
    simpa only [← ang_twist, Function.comp_def] using
      (s.bound ρ).integrable_angFT (twist_smooth hc t) (twist_compact hs t)
  asympt {h} hc hs := by
    obtain ⟨C,p⟩ := e.response hc hs
    refine ⟨(cost h (1/2) + cost h (-1/2)) + C, fun ρ t => ?_⟩
    have hc' : ContDiff ℝ ∞ (probe ρ h t) := contDiff_const.mul (twist_smooth hc t)
    have he : (fun z => probe ρ h t z.1.toAdd * ρ.char z.2) =
        (fun z => h (Energy.x z) * char ρ t z) := by
      ext1 z
      rw [char_eq]
      unfold probe twist Energy.x
      rw [show Multiplicative.ofAdd z.1.toAdd = z.1 from rfl, time_cis]
      ring
    have hs' : HasCompactSupport (probe ρ h t) := (twist_compact hs t).mul_left
    have comm {x y z : ℂ} : x = y-z → z = y-x := by rintro rfl; simp
    rw [transformed, comm (s.formula ρ hc' hs'), sub_sub, he]
    refine (norm_sub_le ..).trans (add_le_add ?_ (p _ (g ρ t)))
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · exact_mod_cast hd ρ
    exact (norm_add_le ..).trans (add_le_add (probe_le ..) (probe_le ..))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
