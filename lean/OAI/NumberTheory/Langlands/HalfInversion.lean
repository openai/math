module

public import OAI.NumberTheory.Langlands.Oscillation
public import OAI.NumberTheory.Langlands.ArchBasic
public import OAI.NumberTheory.Langlands.ExplicitData.AnalyticDefs
import OAI.NumberTheory.Langlands.ArchInversion

/-!
# Half of the explicit distribution by Fourier inversion
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


lemma HasIntegralValue.multiset_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ι → X → ℂ} {g : ι → ℂ} (s : Multiset ι)
    (h : ∀ i ∈ s, HasIntegralValue μ (f i) (g i)) :
    HasIntegralValue μ (fun x ↦ (s.map (f · x)).sum) (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using (HasIntegralValue.zero (μ := μ))
  | @cons a s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    simpa using h.1.add (ih h.2)

lemma HasIntegralValue.tsum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [Countable ι] {f : ι → X → ℂ} {g : ι → ℂ}
    (h : ∀ i, HasIntegralValue μ (f i) (g i))
    (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    HasIntegralValue μ (fun x ↦ ∑' i, f i x) (∑' i, g i) := by
  have hm := fun i ↦ (h i).1.1
  have hL : ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ < ⊤ := by
    simp_rw [← fun i ↦ ofReal_integral_norm_eq_lintegral_enorm (h i).1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨AEStronglyMeasurable.tsum hm, ?_⟩, ?_⟩
  · rw [← lintegral_tsum (fun i ↦ (hm i).enorm)] at hL
    exact lt_of_le_of_lt (lintegral_mono fun x ↦ enorm_tsum_le_tsum_enorm) hL
  · exact (integral_tsum hm hL.ne).trans (tsum_congr fun i ↦ (h i).2)

namespace ExplicitData

variable (D : ExplicitData) {f g : ℝ → ℂ} {σ : ℂ}

lemma primeExp_add_I_mul (σ : ℂ) (t : ℝ) (m) :
    D.primeExp (σ + I*t) m = D.primeExp σ m * exp (-I*t*primeTime m) := by
  simp only [primeExp, primeTerm, mul_assoc, ← exp_add]
  ring_nf

lemma primeInversion (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    (hs : Summable (D.primeExp σ)) :
    HasIntegralValue volume
      (fun t : ℝ ↦ (∑' m, D.primeExp (σ+I*t) m) * g t)
      (2 * π * ∑' m, D.primeTerm f m) := by
  simp_rw [← tsum_mul_right, ← tsum_mul_left]
  apply HasIntegralValue.tsum
  · intro m
    refine ((h.inv (primeTime m)).const_mul (D.primeExp σ m)).congr ?_ ?_
    · intro t; simp only [primeExp_add_I_mul, mul_assoc]
    · simp only [primeExp, primeTerm, neg_mul, exp_neg]
      field_simp
  · simpa [primeExp_add_I_mul, norm_exp, integral_const_mul] using
      hs.norm.mul_right (∫ t, ‖g t‖)

lemma archMultisetInversion (s : Multiset ℂ)
    (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    (ha : ∀ μ ∈ s, 0 < (1/2+(μ+σ)).re)
    (hi : ∀ μ ∈ s, ArchIntegrable μ f) :
    HasIntegralValue volume
      (fun t : ℝ ↦ -(s.map (fun μ ↦ digammaℝ (1/2+(σ+I*t)+μ))).sum * g t)
      (2 * π * (s.map (fun μ ↦ archDist μ f)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (HasIntegralValue.zero (μ := (volume : Measure ℝ)))
  | @cons μ s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ha hi
    have hi' : ArchIntegrable (μ+σ) (fun x ↦ exp (σ*x) * f x) := by
      rw [ArchIntegrable, archIntegrand_exp_mul, add_sub_cancel_right]
      exact hi.1
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ((h.arch ha.1 hi').add (ih ha.2 hi.2)).congr (fun t ↦ ?_) ?_
    · rw [show 1/2+(μ+σ)+I*t = 1/2+(σ+I*t)+μ by ring]
      ring
    · rw [archDist_exp_mul, add_sub_cancel_right, mul_add]

lemma halfInversion (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    (hs : Summable (D.primeExp σ))
    (ha : ∀ μ ∈ D.pos + D.neg, 0 < (1/2+(μ+σ)).re)
    (hi : ∀ μ ∈ D.pos + D.neg, ArchIntegrable μ f) :
    HasIntegralValue volume
      (fun t : ℝ ↦ D.logLaw (σ+I*t) * g t)
      (2 * π * D.half f) := by
  simp only [Multiset.mem_add, or_imp, forall_and] at ha hi
  refine (((D.primeInversion h hs).sub (h.zero.const_mul (D.logQ / 2))).add
    ((archMultisetInversion D.pos h ha.1 hi.1).sub
      (archMultisetInversion D.neg h ha.2 hi.2))).congr (fun t ↦ ?_) ?_
  · unfold logLaw shiftSum; ring
  · simp only [half, shiftSum, ofReal_zero, mul_zero, exp_zero]
    ring

end ExplicitData
end OAI.NumberTheory.Langlands
