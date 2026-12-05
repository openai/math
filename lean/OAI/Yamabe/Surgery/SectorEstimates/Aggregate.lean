module

public import OAI.Yamabe.Localization.TransitionEstimate
import OAI.Yamabe.Manifolds.Space.Local
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-!
# Assembling ramp regions

It is enough to cover the hot region by finitely many sets, each either
small-volume or with good Sobolev constant. Summation loses a factor of
the number of sets.
-/

noncomputable section

namespace Yamabe.Surgery.SectorEstimates
open Set MeasureTheory
open Yamabe.Manifolds Yamabe.Localization

section Indicator
variable {X I : Type} [MeasurableSpace X] (A : I → Set X)
  (s : Finset I) (Q : I → Prop)

private def unionWhere : Set X := ⋃ i ∈ s, ⋃ (_:Q i), A i

private def mark : X → ℝ := (unionWhere A s Q).indicator (fun _ ↦ 1)

variable {A s Q} (hA : ∀ i, MeasurableSet (A i))
include hA in
private lemma meas_union : MeasurableSet (unionWhere A s Q) := by
  unfold unionWhere
  exact Finset.measurableSet_biUnion _ fun i _ ↦ MeasurableSet.iUnion fun _ ↦ hA i

include hA in
private lemma meas_mark : Measurable (mark A s Q) := measurable_const.indicator (meas_union hA)

omit [MeasurableSpace X] in
private lemma mark_in (x : X) : mark A s Q x ∈ Icc 0 1 := by
  by_cases h : x ∈ unionWhere A s Q <;> simp [mark, h]

omit [MeasurableSpace X] in
private lemma mark_one {x : X} {i : I} (hi : i ∈ s) (hq : Q i) (hx : x ∈ A i) :
    mark A s Q x = 1 :=
  indicator_of_mem (show x ∈ unionWhere A s Q from mem_iUnion.mpr
    ⟨i, mem_iUnion.mpr ⟨hi, mem_iUnion.mpr ⟨hq,hx⟩⟩⟩) (fun _ ↦ 1)

omit [MeasurableSpace X] in
private lemma mark_zero (h : ∀ i, ¬ Q i) : mark A s Q = 0 := by
  funext x
  simp [mark, unionWhere, h]

include hA in
private lemma integrate_mark {μ : Measure X} {F : X → ℝ} {B : ℝ}
    (hF : Integrable F μ) (hF0 : ∀ x, 0 ≤ F x)
    (hB : 0 ≤ B)
    (h : ∀ i, Q i → (∫ x in A i, F x ∂μ) ≤ B) :
    ∫ x, mark A s Q x * F x ∂μ ≤ s.card * B := by
  classical
  let U := unionWhere A s Q
  calc
    _ = ∫ x, U.indicator F x ∂μ := by
      congr
      funext x
      by_cases hx : x ∈ unionWhere A s Q <;> simp [U, mark, hx]
    _ ≤ ∫ x, ∑ i ∈ s.filter Q, (A i).indicator F x ∂μ := by
      refine integral_mono (hF.indicator (meas_union hA))
        (integrable_finsetSum _ fun i _ ↦ hF.indicator (hA i)) ?_
      intro x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        simp only [U, unionWhere, mem_iUnion] at hx
        obtain ⟨i, hi, hq, hx⟩ := hx
        simpa [hx] using Finset.single_le_sum
          (f := fun i ↦ (A i).indicator F x)
          (fun i _ ↦ indicator_nonneg (fun x _ ↦ hF0 x) _)
          (Finset.mem_filter.mpr ⟨hi,hq⟩)
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg (fun i _ ↦ indicator_nonneg (fun x _ ↦ hF0 x) _)
    _ ≤ ∑ _i ∈ s.filter Q, B := by
      rw [integral_finsetSum _ fun i _ ↦ hF.indicator (hA i)]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [integral_indicator (hA i)]
      exact h i (Finset.mem_filter.mp hi).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))) hB
end Indicator

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace X]

@[expose] public def BoxSobolev (g : Riemannian X) (A : Set X) (k : ℝ) : Prop :=
  ∀ f e : X → ℝ, Smooth 1 f → Continuous e →
    (∀ x, f x ^ 2 ≤ e x ∧ ∀ v, (diff f x v)^2 ≤ g x v v * e x) →
    (∫ x in A, f x ^ 4 ∂g.volumeMeasure) ≤ k * (∫ x, e x ∂g.volumeMeasure)^2

public lemma BoxSobolev.mono {g : Riemannian X} {A} {k k' : ℝ} (h : BoxSobolev g A k)
    (hle : k ≤ k') : BoxSobolev g A k' :=
  fun f e hf he hd ↦ (h f e hf he hd).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

variable [BorelSpace X] [CompactSpace X]

public lemma aggregate {g : Riemannian X} [IsFiniteMeasure g.volumeMeasure] {R D maxDepth ε : ℝ}
    {hot : Set X}
    {I : Type} {s : Finset I} {A : I → Set X}
    (hA : ∀ i, MeasurableSet (A i))
    (hcover : ∀ x ∈ hot, ∃ i ∈ s, x ∈ A i)
    {k : ℝ} (hk : 0 ≤ k)
    (hloss : s.card * k ≤ Real.exp (-ε*R))
    (hd : ∀ i, (BoxSobolev g (A i) (k / Real.exp (-D*R)) ∧ 1.99 < D) ∨
      (g.volumeMeasure.real (A i) ≤ k * Real.exp (-D*R) ∧ D < maxDepth)) :
    HasTransitionBounds g hot R D maxDepth ε := by
  let bright := fun i ↦ BoxSobolev g (A i) (k / Real.exp (-D*R)) ∧ 1.99 < D
  let dark := fun i ↦ g.volumeMeasure.real (A i) ≤ k * Real.exp (-D*R) ∧ D < maxDepth
  refine ⟨mark A s dark, mark A s bright, meas_mark hA, mark_in,
    meas_mark hA, mark_in, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := hcover x hx
    rcases hd i with hb | hd'
    · exact Or.inr (mark_one hi hb hx)
    · exact Or.inl (mark_one hi hd' hx)
  · calc
      _ = ∫ x, mark A s dark x * 1 ∂g.volumeMeasure := by simp
      _ ≤ s.card * (k * Real.exp (-D*R)) :=
          integrate_mark hA (integrable_const _) (fun _ ↦ zero_le_one)
            (by positivity) (fun i hi ↦ by simpa using hi.1)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  · intro f e hf he hde
    have hint : Integrable (fun x ↦ f x ^ 4) g.volumeMeasure :=
      (hf.continuous.pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ s.card * ((k / Real.exp (-D*R)) * (∫ x, e x ∂g.volumeMeasure)^2) :=
        integrate_mark hA hint (fun _ ↦ by positivity)
          (by positivity) (fun i hi ↦ hi.1 f e hf he hde)
      _ ≤ _ := by rw [← mul_assoc, ← mul_div_assoc]; gcongr
  · intro heq
    exact mark_zero (fun _ h ↦ (ne_of_lt h.2) heq)
  · intro hle
    exact mark_zero (fun _ h ↦ not_lt.mpr hle h.2)

end Yamabe.Surgery.SectorEstimates

end

end OAI
