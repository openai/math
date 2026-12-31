module

public import OAI.Analysis.Langlands.AngularFourierInversion
import OAI.NumberTheory.Langlands.ArchBounds

/-!
# Inverting a logarithmically bounded compensator

Fubini for the oscillation transform of a measure on positive times,
allowing logarithmic divergence at the origin.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


/-- Formula and absolute integrability. -/
def HasIntegralValue {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (a : ℂ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = a

namespace HasIntegralValue

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g : X → ℂ} {a b : ℂ}

lemma congr (hf : HasIntegralValue μ f a) (h : ∀ x, f x = g x) (e : a = b) :
    HasIntegralValue μ g b := funext h ▸ e ▸ hf

lemma add (hf : HasIntegralValue μ f a) (hg : HasIntegralValue μ g b) :
    HasIntegralValue μ (fun x ↦ f x + g x) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma sub (hf : HasIntegralValue μ f a) (hg : HasIntegralValue μ g b) :
    HasIntegralValue μ (fun x ↦ f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

lemma const_mul (hf : HasIntegralValue μ f a) (b : ℂ) :
    HasIntegralValue μ (fun x ↦ b * f x) (b*a) :=
  ⟨hf.1.const_mul b, by rw [integral_const_mul, hf.2]⟩

lemma zero : HasIntegralValue μ (fun _ ↦ 0) 0 :=
  ⟨integrable_zero _ _ _, integral_zero _ _⟩

end HasIntegralValue

/-- A test together with an inverse kernel `g` (typically `angFT f`). -/
structure Inverts (f g : ℝ → ℂ) : Prop where
  continuous : Continuous g
  log_int : Integrable fun t ↦ ‖g t‖ * Real.log (2+|t|)
  inv (x : ℝ) : HasIntegralValue volume (fun t : ℝ ↦ exp (-I*t*x) * g t) (2*π*f x)

variable {f g : ℝ → ℂ}

lemma Inverts.zero (h : Inverts f g) :
    HasIntegralValue volume g (2*π*f 0) := by
  simpa using h.inv 0

/-- Sufficient growth condition for Fourier inversion on the subtracted term. -/
structure HasLogOsc (μ : Measure ℝ) : Prop where
  pos : ∀ᵐ x ∂μ, 0 < x
  int : Integrable (fun x ↦ x) μ
  bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
    (∫ x, min (T*x) 2 ∂μ) ≤ C * Real.log (2+T)

lemma norm_exp_neg_I_sub_one (t x : ℝ) :
    ‖exp (-I*t*x) - 1‖ ≤ min (|t| * |x|) 2 := by
  apply le_min
  · simpa using norm_exp_sub_exp_le (z := -I*t*x) (w := 0) (c := 0)
      (by simp) (by simp)
  · exact (norm_sub_le ..).trans (by norm_num [norm_exp])

variable {μ : Measure ℝ} [SFinite μ]

lemma Inverts.integrable_prod_min (h : Inverts f g) (hm : HasLogOsc μ) :
    Integrable (fun z : ℝ × ℝ ↦ min (|z.1| * z.2) 2 * ‖g z.1‖)
      (volume.prod μ) := by
  have cg := h.continuous
  have m : Measurable (fun z : ℝ × ℝ ↦ min (|z.1| * z.2) 2 * ‖g z.1‖) := by fun_prop
  rw [integrable_prod_iff m.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun t ↦ ?_
    dsimp only
    apply Integrable.mul_const
    refine ((hm.int).const_mul |t|).mono' (by fun_prop) ?_
    filter_upwards [hm.pos] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_left ..
  obtain ⟨C, _, hb⟩ := hm.bound
  refine (h.log_int.mul_const C).mono'
    m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  refine ae_of_all _ fun t ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  have ae : (fun x ↦ ‖min (|t| * x) 2 * ‖g t‖‖)
      =ᵐ[μ] (fun x ↦ min (|t| * x) 2 * ‖g t‖) := by
    filter_upwards [hm.pos] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
  rw [integral_congr_ae ae, integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (hb |t| (abs_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

lemma Inverts.osc (h : Inverts f g) (hm : HasLogOsc μ)
    {d : ℝ → ℝ} {k : ℝ → ℂ}
    (md : Measurable d) (hd : ∀ x, |d x| = |x|)
    (mk : Measurable k) (hk : ∀ x, ‖k x‖ ≤ 1) :
    HasIntegralValue volume (fun t : ℝ ↦
        (∫ x, (exp (-I*t*d x) - 1) * k x ∂μ) * g t)
      (2*π * ∫ x, (f (d x) - f 0) * k x ∂μ) := by
  let p (t x : ℝ) := (exp (-I*t*d x)-1) * k x * g t
  have hi : Integrable (Function.uncurry p) (volume.prod μ) := by
    have cg := h.continuous
    refine (h.integrable_prod_min hm).mono' ?_ ?_
    · unfold Function.uncurry p; fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm.pos] with z hz
    unfold Function.uncurry p
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply (mul_le_of_le_one_right (norm_nonneg _) (hk z.2)).trans
    simpa only [hd, abs_of_pos hz] using norm_exp_neg_I_sub_one z.1 (d z.2)
  simp_rw [← integral_mul_const]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  exact HasIntegralValue.congr (((h.inv (d x)).sub h.zero).const_mul (k x))
    (g := fun t ↦ p t x) (fun _ ↦ by unfold p; ring) (by ring) |>.2

end OAI.NumberTheory.Langlands
