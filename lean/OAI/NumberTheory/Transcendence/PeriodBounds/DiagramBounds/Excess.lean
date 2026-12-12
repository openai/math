module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Propagation of `L²` errors above an allowance

`Excess μ f c e`: pointwise upper bound by `c` plus a function of `L²` norm
at most `e`. Works even for nonmeasurable costs. In particular, with a tiny
`e`, simultaneously get an RMS bound (for measurable nonnegative costs)
and tiny probability of exceeding the allowance `c` by much.
Simple calculus using the standard `lpNorm` library.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
open MeasureTheory Filter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

def Excess (μ : Measure X) (f : X → ℝ) (c e : ℝ) : Prop :=
  ∃ g : X → ℝ, MemLp g 2 μ ∧ lpNorm g 2 μ ≤ e ∧ ∀ x, f x ≤ c + g x

namespace Excess

variable {f f' : X → ℝ} {c e c' e' : ℝ}

lemma nonneg (h : Excess μ f c e) : 0 ≤ e :=
  let ⟨_, _, w, _⟩ := h
  lpNorm_nonneg.trans w

lemma mono (h : Excess μ f c e)
    (hf : ∀ x, f' x ≤ f x) (hc : c ≤ c') (he : e ≤ e') : Excess μ f' c' e' :=
  let ⟨g, m, w, l⟩ := h
  ⟨g, m, w.trans he, fun x => (hf x).trans ((l x).trans (add_le_add_left hc _))⟩

lemma of_le (h : ∀ x, f x ≤ c) : Excess μ f c 0 :=
  ⟨0, MemLp.zero, by simp, by simpa⟩

lemma const (μ : Measure X) (c : ℝ) : Excess μ (fun _ => c) c 0 := of_le fun _ => le_rfl

lemma add (h : Excess μ f c e) (h' : Excess μ f' c' e') :
    Excess μ (fun x => f x + f' x) (c+c') (e+e') := by
  obtain ⟨g,m,w,l⟩ := h
  obtain ⟨g',m',w',l'⟩ := h'
  refine ⟨g+g', m.add m', (lpNorm_add_le m (by norm_num)).trans (add_le_add w w'), fun x => ?_⟩
  exact (add_le_add (l x) (l' x)).trans_eq (add_add_add_comm ..)

lemma mul {a : ℝ} (h : Excess μ f c e) (ha : 0 ≤ a) :
    Excess μ (fun x => a * f x) (a*c) (a*e) := by
  obtain ⟨g,m,w,l⟩ := h
  refine ⟨a • g, m.const_mul a, ?_, fun x => ?_⟩
  · rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left w ha
  · exact (mul_le_mul_of_nonneg_left (l x) ha).trans_eq (mul_add ..)

lemma div {a : ℝ} (h : Excess μ f c e) (ha : 0 ≤ a) :
    Excess μ (fun x => f x / a) (c/a) (e/a) := by
  simpa [div_eq_inv_mul] using h.mul (inv_nonneg.mpr ha)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → X → ℝ} {c e : ι → ℝ}
    (h : ∀ i ∈ s, Excess μ (f i) (c i) (e i)) :
    Excess μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const μ 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma lpNorm_eq (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = √(∫ x, f x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf]
  norm_num [Real.sqrt_eq_rpow, one_div]

lemma sq_lpNorm_eq (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpNorm_eq hf, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma of_integral (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => f x ^ 2) μ)
    (he : 0 ≤ e) (w : ∫ x, f x ^ 2 ∂μ ≤ e^2) :
    Excess μ f 0 e :=
  ⟨f, (memLp_two_iff_integrable_sq hf).2 hi,
    by rw [lpNorm_eq hf]; exact Real.sqrt_le_iff.mpr ⟨he,w⟩, by simp⟩

lemma of_sqrt {g : X → ℝ} (hi : Integrable g μ)
    (h0 : ∀ x, 0 ≤ g x) (he : 0 ≤ e) (w : ∫ x, g x ∂μ ≤ e^2)
    (h : ∀ x, f x ≤ c + √(g x)) : Excess μ f c e := by
  have v : Excess μ (fun x => √(g x)) 0 e := by
    exact of_integral (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (by simpa [Real.sq_sqrt (h0 _)]) he (by simpa [Real.sq_sqrt (h0 _)])
  exact ((const μ c).add v).mono h (by simp) (by simp)

lemma at_zero (h : Excess μ f 0 e) (hf : AEStronglyMeasurable f μ)
    (h0 : ∀ x, 0 ≤ f x) : MemLp f 2 μ ∧ lpNorm f 2 μ ≤ e := by
  obtain ⟨g,m,w,l⟩ := h
  have hg x : ‖f x‖ ≤ g x := by rw [Real.norm_of_nonneg (h0 x)]; simpa using l x
  exact ⟨m.of_le hf (.of_forall fun x => (hg x).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)),
    (lpNorm_mono_real m hg).trans w⟩

lemma pos (h : Excess μ f c e) (hf : AEStronglyMeasurable f μ) :
    MemLp (fun x => max (f x - c) 0) 2 μ ∧ lpNorm (fun x => max (f x - c) 0) 2 μ ≤ e := by
  have a : Continuous (fun x => max (x-c) 0) := by fun_prop
  refine at_zero ?_ (a.comp_aestronglyMeasurable hf)
    (fun _ => le_max_right ..)
  obtain ⟨g,m,w,l⟩ := h
  refine ⟨_, m.norm, by rw [lpNorm_norm m.aestronglyMeasurable]; exact w, fun x => ?_⟩
  simp only [zero_add, Real.norm_eq_abs]
  exact max_le ((sub_le_iff_le_add'.mpr (l x)).trans (le_abs_self _)) (abs_nonneg _)

lemma pull (h : Excess μ f c e) {p : Y → X} (hp : MeasurePreserving p ν μ) :
    Excess ν (f ∘ p) c e := by
  obtain ⟨g,m,w,l⟩ := h
  have v := m.comp_measurePreserving hp
  refine ⟨g ∘ p, v, ?_, fun x => l (p x)⟩
  rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving m.aestronglyMeasurable hp,
    toReal_eLpNorm]
  exact w

lemma project {p : Y → X} (hp : MeasurePreserving p ν μ)
    (hf : AEStronglyMeasurable f μ)
    (h : Excess ν (f ∘ p) c e) : Excess μ f c e := by
  let g x := max (f x - c) 0
  have a : Continuous (fun x => max (x-c) 0) := by fun_prop
  have v : AEStronglyMeasurable g μ := a.comp_aestronglyMeasurable hf
  obtain ⟨m,w⟩ := h.pos (hf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving)
  have eq : eLpNorm (g ∘ p) 2 ν = eLpNorm g 2 μ :=
    eLpNorm_comp_measurePreserving v hp
  refine ⟨g, show eLpNorm g 2 μ < ⊤ from eq ▸ m, ?_, fun x => sub_le_iff_le_add'.mp (le_max_left ..)⟩
  rw [← toReal_eLpNorm, ← eq, toReal_eLpNorm]
  exact w

lemma markov [IsFiniteMeasure μ] (h : Excess μ f c e) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * μ.real {x | c+t ≤ f x} ≤ e^2 := by
  obtain ⟨g,m,w,l⟩ := h
  refine ((mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) m.integrable_sq _)).trans ?_
  · exact fun x hx => pow_le_pow_left₀ ht (le_of_add_le_add_left (le_trans hx (l x))) 2
  · rw [← sq_lpNorm_eq m.aestronglyMeasurable]
    exact pow_le_pow_left₀ lpNorm_nonneg w _

variable [IsProbabilityMeasure μ]

lemma lower (h : Excess μ f c e) (hl : c' ≤ c) :
    Excess μ f c' ((c-c')+e) := by
  have a : Excess μ (fun _ => 0) (c'-c) (c-c') :=
    ⟨fun _ => c-c', memLp_const _, by
      simp [Real.norm_of_nonneg (sub_nonneg.mpr hl)], by intro x; rw [sub_add_sub_cancel, sub_self]⟩
  simpa using a.add h

lemma zero (h : Excess μ f c e) (hc : 0 ≤ c) : Excess μ f 0 (c+e) := by
  simpa using h.lower hc

lemma integral_sq (h : Excess μ f c e) (hc : 0 ≤ c) (hf : AEStronglyMeasurable f μ)
    (h0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x => f x ^ 2) μ ∧ ∫ x, f x ^ 2 ∂μ ≤ (c+e)^2 :=
  let v := (h.zero hc).at_zero hf h0
  ⟨v.1.integrable_sq, (sq_lpNorm_eq hf).symm.le.trans
    (pow_le_pow_left₀ lpNorm_nonneg v.2 2)⟩

end Excess
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
