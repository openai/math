module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# An interface for integrable random variables and their means
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

structure Average (μ : Measure Ω) (a : ℝ) (f : Ω → ℝ) : Prop where
  integrable : Integrable f μ
  integral_eq : ∫ i, f i ∂μ = a

namespace Average

variable {μ : Measure Ω} {a b : ℝ} {f g : Ω → ℝ}

lemma const [IsProbabilityMeasure μ] (a : ℝ) : Average μ a (fun _ => a) :=
  ⟨integrable_const a, by simp⟩

lemma congr (hf : Average μ a f) (h : f =ᵐ[μ] g) : Average μ a g :=
  ⟨hf.integrable.congr h, (integral_congr_ae h.symm).trans hf.integral_eq⟩

lemma eq (hf : Average μ a f) (hg : Average μ b g) (h : f =ᵐ[μ] g) : a = b :=
  hf.integral_eq.symm.trans ((integral_congr_ae h).trans hg.integral_eq)

lemma add (hf : Average μ a f) (hg : Average μ b g) :
    Average μ (a + b) (fun i => f i + g i) :=
  ⟨hf.integrable.add hg.integrable, by
   rw [integral_add hf.integrable hg.integrable, hf.integral_eq, hg.integral_eq]⟩

lemma sub (hf : Average μ a f) (hg : Average μ b g) :
    Average μ (a - b) (fun i => f i - g i) :=
  ⟨hf.integrable.sub hg.integrable, by
   rw [integral_sub hf.integrable hg.integrable, hf.integral_eq, hg.integral_eq]⟩

lemma const_mul (hf : Average μ a f) (c : ℝ) : Average μ (c * a) (fun i => c * f i) :=
  ⟨hf.integrable.const_mul _, by rw [integral_const_mul, hf.integral_eq]⟩

lemma div_const (hf : Average μ a f) (c : ℝ) : Average μ (a / c) (fun i => f i / c) :=
  ⟨hf.integrable.div_const _, by rw [integral_div, hf.integral_eq]⟩

lemma le (hf : Average μ a f) (hg : Average μ b g) (h : f ≤ᵐ[μ] g) : a ≤ b := by
  rw [← hf.integral_eq, ← hg.integral_eq]
  exact integral_mono_ae hf.integrable hg.integrable h

lemma zero_iff (hf : Average μ a f) (h : 0 ≤ᵐ[μ] f) :
    a = 0 ↔ ∀ᵐ i ∂μ, f i = 0 := by
  rw [← hf.integral_eq]
  exact integral_eq_zero_iff_of_nonneg_ae h hf.integrable

lemma eq_iff (hf : Average μ a f) (hg : Average μ b g) (h : f ≤ᵐ[μ] g) :
    a = b ↔ f =ᵐ[μ] g := by
  rw [eq_comm, ← sub_eq_zero, (hg.sub hf).zero_iff]
  · simp [sub_eq_zero, eq_comm, EventuallyEq]
  · exact h.mono fun _ => sub_nonneg.mpr

end Average

end OAI.NumberTheory.Langlands.LMS
