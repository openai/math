module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Swell
import OAI.Analysis.Langlands.AngularFourierInversion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Widened tones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


lemma Quick.bdd {f} (h : Quick f) : ∃ c, 0 ≤ c ∧ ∀ t, f t ≤ c := by
  obtain ⟨c,hc⟩ := h 0
  simp only [pow_zero,one_mul] at hc
  exact ⟨max c 0,le_max_right .., fun t => (hc t).trans (le_max_left ..)⟩

lemma Quick.translate {f} (h : Quick f) (hf : 0 ≤ f) (a : ℝ) :
    Quick (fun t => f (t-a)) := by
  intro n
  obtain ⟨c,hc⟩ := h n
  refine ⟨(1+|a|)^n * c,fun t => le_trans ?_
    (mul_le_mul_of_nonneg_left (hc (t-a)) (by positivity))⟩
  rw [←mul_assoc, ←mul_pow]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [abs_sub_abs_le_abs_sub t a, mul_nonneg (abs_nonneg a) (abs_nonneg (t-a))]

def phase (a x : ℝ) : ℂ := Complex.exp (Complex.I * ↑(-a) * x)

lemma phase_norm (a x) : ‖phase a x‖ = 1 := by simp [phase,Complex.norm_exp]

lemma phase_neg (a x) : phase (-a) x = conj (phase a x) := by
  simp [phase,← Complex.exp_conj]

lemma phase_zero (x) : phase 0 x = 1 := by simp [phase]

def tone (a : ℝ) (u : Pulse) : Pulse :=
  Pulse.mk (fun x => phase a x * u x) (u.signal.continuous_mul (g := phase a)
    (by unfold phase; fun_prop))

variable {u : Pulse}

lemma tone_apply (a x) : tone a u x = phase a x * u x := rfl

lemma Smooth.tone (h : Smooth u) (a) : Smooth (tone a u) := by
  change ContDiff ℝ _ (fun x => phase a x * u x)
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold phase; unfold Smooth at h; fun_prop

lemma tone_ft (a t) : angFT (tone a u) t = angFT u (t-a) := by
  rw [sub_eq_add_neg]
  exact angFT_exp_smul u (-a) t

def wide (u : Pulse) (n : ℕ) : Pulse :=
  ((n:ℝ)+1)⁻¹ • swell u ((n:ℝ)+1)

lemma Sunny.wide (h : Sunny u) (n) : Sunny (wide u n) :=
  (h.swell _).smul (by positivity)

lemma Smooth.wide (h : Smooth u) (n) : Smooth (wide u n) :=
  (h.swell _).smul _

lemma wide_ft (n t) : angFT (wide u n) t = angFT u (((n:ℝ)+1)*t) := by
  rw [wide,← Complex.coe_smul,Reading.coe_smul,Pi.smul_def,angFT_const_smul,
    swell_ft (by positivity),Complex.coe_smul,inv_smul_smul₀ (by positivity)]

lemma wide_dom (h : Smooth u) :
    ∃ b, Quick b ∧ ∀ n t, ‖angFT (wide u n) t‖ ≤ b t := by
  obtain ⟨g,hg,hg'⟩ := (Quick.ft h u.signal.hasCompactSupport).swell
  exact ⟨g,hg,fun n t => by rw [wide_ft]; exact hg' _ _ (by simp)⟩

lemma wide_tends (hm : (∫ x, u x) = 1) (t) :
    Tendsto (fun n => angFT (wide u n) t) atTop (𝓝 (if t=0 then 1 else 0)) := by
  simp_rw [wide_ft]
  split
  · subst t; simp [angFT_zero,hm]
  · rename_i h
    apply (tendsto_angFT _).comp
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact Tendsto.comp (Homeomorph.mulRight₀ _ h).map_cocompact.le
      (ht.mono_right atTop_le_cocompact)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
