module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.Arch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.NumberTheory.Langlands.TimeCorrWeil
import OAI.NumberTheory.Langlands.CorrStep
import OAI.NumberTheory.Langlands.IsCorrInput.CorrWeight

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse

open Analysis.Langlands

open Set MeasureTheory

variable {p : Pulse}

lemma Basic.input_a (h : p.Basic) : IsCorrInput p.a := by
  refine .of_step ?_ h.step
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h.support.trans Ioc_subset_Icc_self)

lemma Basic.input_f (h : p.Basic) : IsCorrInput p.f := by
  have e : p.f = fun t => Real.exp ((1/2)*t) • p.a t := by
    ext t
    rw [smul_eq_mul, show (1/2)*t = t/2 by ring]
    rfl
  rw [e]
  exact h.input_a.exp_weight _

lemma Basic.input (h : p.Basic) : IsCorrInput (fun t => (p.f t : ℂ)) :=
  h.input_f.lipschitz_comp Complex.ofRealCLM.lipschitzWith Complex.ofReal_zero

lemma Basic.weil (h : p.Basic) : IsWeilTest p.corr :=
  isWeilTest_timeCorr h.input h.input

lemma Basic.support_f (h : p.Basic) : Function.support p.f ⊆ Ioc 0 p.D := by
  intro x hx
  exact h.support (fun e => hx (show p.f x = 0 by rw [f, e, mul_zero]))

lemma Basic.f_nonneg (h : p.Basic) (x) : 0 ≤ p.f x :=
  mul_nonneg (Real.exp_pos _).le (h.nonneg x)

lemma Basic.support_corr (h : p.Basic) : Function.support p.corr ⊆ Ioo (-p.D) p.D := by
  intro t ht
  obtain ⟨x, h1, h2⟩ := timeCorr_support ht
  obtain ⟨_, _⟩ := h.support_f (a := x) (by simpa using h1)
  obtain ⟨_, _⟩ := h.support_f (a := x+t) (by simpa using h2)
  constructor <;> linarith

lemma Basic.norm_corr_le (h : p.Basic) (t) : ‖p.corr t‖ ≤ p.energy :=
  norm_timeCorr_self_le h.input.integrable_sq t

lemma corr_eq (p : Pulse) (t) :
    p.corr t = ↑(∫ x, p.f x * p.f (x+t)) := by
  simp [corr, timeCorr, ← integral_complex_ofReal]

@[simp] lemma corr_im (p : Pulse) (t) : (p.corr t).im = 0 := by simp [corr_eq]

@[simp] lemma ofReal_re_corr (p : Pulse) (t) : ↑(p.corr t).re = p.corr t := by simp [corr_eq]

@[simp] lemma conj_corr (p : Pulse) (t) : (starRingEnd ℂ) (p.corr t) = p.corr t :=
  by simp [corr_eq]

@[simp] lemma corr_neg (p : Pulse) (t) : p.corr (-t) = p.corr t :=
  (timeCorr_neg _ _ _).trans (conj_corr p t)

@[simp] lemma corr_zero (p : Pulse) : p.corr 0 = p.energy :=
  (ofReal_re_corr p 0).symm

lemma Basic.corr_re_nonneg (h : p.Basic) (t) : 0 ≤ (p.corr t).re := by
  rw [corr_eq, Complex.ofReal_re]
  exact integral_nonneg fun x => mul_nonneg (h.f_nonneg _) (h.f_nonneg _)

lemma energy_eq (p : Pulse) : p.energy = ∫ x, p.f x ^ 2 := by
  rw [energy, corr_eq, Complex.ofReal_re]
  simp only [add_zero, sq]

lemma energy_nonneg (p : Pulse) : 0 ≤ p.energy := by
  rw [energy_eq]
  exact integral_nonneg fun _ => sq_nonneg _

lemma f_sq (p : Pulse) (x) : p.f x ^ 2 = Real.exp x * p.a x ^ 2 := by
  rw [f, mul_pow, sq, ← Real.exp_add, add_halves]

lemma energy_eq_a (p : Pulse) : p.energy = ∫ x, Real.exp x * p.a x ^ 2 := by
  rw [energy_eq]
  simp only [f_sq]

lemma Basic.energy_integrable (h : p.Basic) :
    Integrable (fun x => Real.exp x * p.a x ^ 2) := by
  simpa [f_sq] using h.input.integrable_sq

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
