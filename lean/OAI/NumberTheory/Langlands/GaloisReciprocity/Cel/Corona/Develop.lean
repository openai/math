module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Sepia
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Bounded density of the echo at positive times
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}


open ProbabilityTheory

lemma unskin {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {δ : ℝ} (hp : 0 < δ) (gap : ∀ x ≤ δ, f x = 0) :
    ∃ g, Continuous g ∧ HasCompactSupport g ∧ skin g = f := by
  refine ⟨fun y => f (Real.exp y) / Real.exp y, ?_, ?_, ?_⟩
  · exact (hf.comp Real.continuous_exp).div
      (Complex.continuous_ofReal.comp Real.continuous_exp)
      (fun y => Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne')
  · have k := hc.inter_right (isClosed_Ici (a := δ))
    refine .of_support_subset_isCompact (k.image_of_continuousOn
      (f := Real.log) (fun x hx => (Real.continuousAt_log
        (hp.trans_le hx.2).ne').continuousWithinAt)) ?_
    intro y hy
    have ne : f (Real.exp y) ≠ 0 := by
      intro e; apply hy; simp [e]
    exact ⟨_,⟨subset_closure ne, le_of_not_ge (fun h => ne (gap _ h))⟩,Real.log_exp _⟩
  · funext x
    rcases le_or_gt x 0 with h | h
    · rw [skin_zero _ _ h,gap _ (h.trans hp.le)]
    simp [skin,brown,h.le,Real.exp_log h]
    field_simp

structure Developed (i : Mode L) (b : ℝ → ℂ) : Prop where
  measurable : Measurable b
  bound x : ‖b x‖ ≤ 1
  eq {f} : ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ {δ : ℝ}, 0 < δ → (∀ x ≤ δ, f x = 0) →
    s.echoAt i f = ∫ x, f x * b x ∂betaMeasure s.S

theorem develop (i : Mode L) : ∃ b, s.Developed i b := by
  obtain ⟨k⟩ := flash_exists L
  obtain ⟨K,hK,val⟩ := (s.sepia_tests k).exists_kernel
  let v t := ∫ y, i.e y ∂K t
  have vm : Measurable v :=
    i.continuous_e.measurable.stronglyMeasurable.integral_kernel.measurable
  refine ⟨fun x => v (Real.log x) / i.peak, (vm.comp Real.measurable_log).div_const _, ?_,?_⟩
  · intro x
    rw [norm_div,Complex.norm_of_nonneg i.peak_pos.le,div_le_one i.peak_pos]
    simpa using norm_integral_le_of_norm_le_const
      (ae_of_all (K (Real.log x)) i.norm_e)
  intro f hf hc δ hp gap
  let u := Pulse.mk f (.of_continuous hf.continuous hc)
  obtain ⟨g,c,b,e⟩ := unskin hf.continuous hc hp gap
  have h : s.Sepia k (fun z => g z.1 * i.e z.2) (i.peak * s.echoAt i f) :=
    ⟨(c.comp continuous_fst).mul (i.continuous_e.comp continuous_snd),
     compact_sep b _, _, s.after_chord k (u := u) hf i, fun p => by
      rw [chord_apply]
      change f _ * _ = _
      rw [← e,skin,brown,brown,mul_assoc]⟩
  have q := val _ _ h
  simp only [integral_const_mul] at q
  change (∫ x, g x * v x ∂s.emulsion) = _ at q
  rw [s.skin_integral (f := fun x => g x * v x) (c.measurable.mul vm)] at q
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr i.peak_pos.ne')
  rw [← q,← integral_const_mul]
  congr 1
  funext x
  rw [← e]; simp only [skin,brown]
  have := i.peak_pos
  field_simp

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
