module

public import OAI.Analysis.Langlands.Square.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Scalar cost charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open Analysis.Langlands.Square Filter MeasureTheory

/-- Scalar cost. -/
def chi (δ t : ℝ) := t + δ * t^2

namespace chi

variable {δ x y r : ℝ}

lemma zero : chi δ 0 = 0 := by simp [chi]

lemma nonneg (hδ : 0 ≤ δ) (hx : 0 ≤ x) : 0 ≤ chi δ x := by unfold chi; positivity

lemma le (hδ : 0 ≤ δ) : x ≤ chi δ x := by
  unfold chi
  exact le_add_of_nonneg_right (by positivity)

lemma mono (hδ : 0 ≤ δ) (hx : 0 ≤ x) (h : x ≤ y) : chi δ x ≤ chi δ y :=
  add_le_add h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) hδ)

lemma scale (hx : 0 ≤ x) (hr : 1 ≤ r) :
    chi δ (r*x) ≤ r^2 * chi δ x := by
  unfold chi
  rw [mul_add,mul_left_comm (r^2), ← mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide)) hx) le_rfl

lemma sub (δ x y : ℝ) :
    chi δ x - chi δ y = (x-y)*(1+δ*(x+y)) := by unfold chi; ring

lemma add (δ x y : ℝ) :
    chi δ (x+y) = chi δ x + chi δ y + 2*δ*x*y := by unfold chi; ring

lemma mul (δ x : ℝ) : chi δ x = x*(1 + δ*x) := by unfold chi; ring

end chi

def charge (δ : ℝ) (p : Angle → ℝ) (s : Set Angle) : ℝ :=
  ∫ a in s, chi δ (p a) ∂ω

namespace charge
variable {p : Angle → ℝ} {δ H : ℝ} {s t : Set Angle}

lemma const (δ H) (s : Set Angle) :
    charge δ (fun _ => H) s = ω.real s * chi δ H := by
  rw [charge, setIntegral_const, smul_eq_mul]

lemma nonneg (hδ : 0 ≤ δ) (hp : ∀ᵐ a ∂ω, 0 ≤ p a) : 0 ≤ charge δ p s :=
  integral_nonneg_of_ae <| ae_restrict_of_ae <| hp.mono (fun _ h => chi.nonneg hδ h)

lemma integrable (hp : Continuous p) : Integrable (fun a => chi δ (p a)) ω := by
  have hc : Continuous (fun a => chi δ (p a)) := by unfold chi; fun_prop
  have hi : IntegrableOn (fun a => chi δ (p a)) arc ω :=
    hc.continuousOn.integrableOn_compact isCompact_arc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_arc] at hi

lemma sub (hp : Continuous p) (ht : MeasurableSet t) (h : t ⊆ s) :
    charge δ p s - charge δ p t = charge δ p (s \ t) :=
  (setIntegral_sdiff ht (integrable hp).integrableOn h).symm

lemma bound (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hp : Continuous p)
    (h : ∀ᵐ a ∂ω, p a ∈ Set.Icc 0 H) :
    charge δ p s ≤ chi δ H := by
  calc
    _ ≤ charge δ (fun _ => H) s := integral_mono_ae (integrable hp).integrableOn
        (integrable continuous_const).integrableOn <|
      ae_restrict_of_ae <| h.mono (fun _ h => chi.mono hδ h.1 h.2)
    _ ≤ _ := by rw [const]; exact mul_le_of_le_one_left (chi.nonneg hδ hH) measureReal_le_one

lemma bound_on (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hp : Continuous p)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ᵐ a ∂ω, a ∈ s → p a = 0 ∨ p a ∈ Set.Icc 0 H ∧ a ∈ t) :
    charge δ p s ≤ ω.real t * chi δ H := by
  rw [← const, charge, charge, ← integral_indicator hs, ← integral_indicator ht]
  have hn (a : Angle) : 0 ≤ t.indicator (fun _ => chi δ H) a :=
    Set.indicator_nonneg (fun _ _ => chi.nonneg hδ hH) _
  apply integral_mono_ae ((integrable hp).indicator hs)
    ((integrable continuous_const).indicator ht)
  filter_upwards [h] with a ha
  by_cases has : a ∈ s
  · rw [Set.indicator_of_mem has]
    rcases ha has with he|⟨⟨hn',hle⟩,hat⟩
    · rw [he, chi.zero]; exact hn _
    rw [Set.indicator_of_mem hat]
    exact chi.mono hδ hn' hle
  · rw [Set.indicator_of_notMem has]
    exact hn _

end charge

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
