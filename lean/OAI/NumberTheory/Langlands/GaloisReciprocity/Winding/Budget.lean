module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Isolation
import Mathlib.Tactic.Linarith

/-!
# Scalar budget in the winding bound

The budget for the quadratic cost on scalar stamps is phrased only in
terms of diagonal evaluations and an upper bound on the sum of single
stamps. It handles the cancellation between this sum and the loss of
the full tuple, which is what makes the error bound independent of the
root discriminant at the coefficient prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- Budget for a scalar combined cost `f` on the age box `[0,c]`:
height plus loss. Here `W` is the reference linear width contribution;
`H` is the actual full-height baseline; `K` is the loss on the full
tuple. `D` bounds error payments. -/
structure Budget (f : (ι → ℝ) → ℝ) (c : ι → ℝ) (W H K D : ℝ) : Prop
    extends CubeCost f c where
  nonneg : 0 ≤ c
  diag {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (t • c) = W * t + (H - W + K) * t ^ 2
  singles {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∑ i, f (swapIn 0 (t • c) {i}) ≤ W * t + (K + D) * t ^ 2
  error : |H - W| ≤ D

namespace Budget

variable {f : (ι → ℝ) → ℝ} {c : ι → ℝ} {W H K D : ℝ}
    (b : Budget f c W H K D)

include b

lemma D_nonneg : 0 ≤ D := (abs_nonneg _).trans b.error

lemma remainder_bound {s t : ℝ} (hs : s = 0 ∨ s = 1) (ht : t ∈ Set.Icc 0 1) :
    remainder f (s • c) (t • c) ≤ 2 * D * (t - s) ^ 2 := by
  have hd : |t - s| ∈ Set.Icc 0 1 := by
    refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
    rcases hs with h | h <;> constructor <;> linarith only [h, ht.1, ht.2]
  rw [b.toCubeCost.remainder_endpoint b.nonneg hs ht, b.toCubeCost.remainder_zero, b.diag hd]
  refine (sub_le_sub (b.singles hd) le_rfl).trans ?_
  rw [sq_abs]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp b.error).1 (sq_nonneg (t - s))]

lemma winding_bound {s t : ℝ} (hs : s = 0 ∨ s = 1) (ht : t ∈ Set.Icc 0 1) :
    f (t • c) + remainder f (s • c) (t • c) ≤ H * t + 2 * D * |t - s| + K * t ^ 2 := by
  rw [b.diag ht]
  have ht2 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hw := mul_le_mul_of_nonneg_right (abs_le.mp b.error).1 ht2
  have hd := mul_nonneg b.D_nonneg ht2
  have hr := b.remainder_bound hs ht
  rcases hs with rfl | rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [hr, hd, hw]
  · rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith only [hr, hd, hw]

/-- For comparison to the linear baseline (not necessarily small
near t=1). Uses only the sum of singles. -/
lemma linear_bound {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (t • c) + remainder f 0 (t • c) ≤ W * t + (K + D) * t ^ 2 := by
  rw [b.toCubeCost.remainder_zero, add_sub_cancel]
  exact b.singles ht

end Budget

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- Mixing comparison for a deviated tuple `y`.

At either scalar baseline (`0` or full) there is a companion tuple `x`
from which changes to `y` have diminishing returns. Making just one change
is dominated by the corresponding scalar average, with thickness fraction
`t` on the changed coordinate.
-/
structure RotorMix (F : (ι → X) → ℝ) (f : (ι → ℝ) → ℝ) (c : ι → ℝ)
    (μ : Measure Ω) (t : Ω → ℝ) (y : ι → X) : Prop where
  mem : ∀ᵐ z ∂μ, t z ∈ Set.Icc 0 1
  meas : AEMeasurable t μ
  isolated {s : ℝ} (hs : s = 0 ∨ s = 1) :
    ∃ x : ι → X, CheapChanges F x y ∧ F x = f (s • c) ∧
      (∀ i, Integrable (fun z => f (swapIn (s • c) (t z • c) {i})) μ) ∧
      ∀ i, F (swapIn x y {i}) ≤ ∫ z, f (swapIn (s • c) (t z • c) {i}) ∂μ

namespace RotorMix

variable {F : (ι → X) → ℝ} {f : (ι → ℝ) → ℝ} {c : ι → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Ω → ℝ} {y : ι → X}
    (r : RotorMix F f c μ t y) {W H K D : ℝ}

include r

omit [Fintype ι] in
lemma integrable : Integrable t μ := by
  refine (integrable_const (1 : ℝ)).mono' r.meas.aestronglyMeasurable ?_
  filter_upwards [r.mem] with z hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2

omit [Fintype ι] in
lemma integrable_sq : Integrable (fun z => t z ^ 2) μ := by
  refine (integrable_const (1 : ℝ)).mono' (r.meas.pow_const _).aestronglyMeasurable ?_
  filter_upwards [r.mem] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hz.1 hz.2

lemma winding (b : Budget f c W H K D) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    F y ≤ H * (∫ z, t z ∂μ) + 2 * D * (∫ z, |t z - s| ∂μ) + K * (∫ z, t z ^ 2 ∂μ) := by
  obtain ⟨x, hx, he, hi, hl⟩ := r.isolated hs
  have it := r.integrable.const_mul H
  have is := (r.integrable.sub' (integrable_const s)).abs.const_mul (2 * D)
  have its : Integrable (fun x => H * t x + 2 * D * |t x - s|) μ := it.add is
  have ik := r.integrable_sq.const_mul K
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add it is, ← integral_add its ik]
  refine hx.isolate f (s • c) (fun z => t z • c) he hi hl _ (its.add ik) ?_
  filter_upwards [r.mem] with z hz
  exact b.winding_bound hs hz

lemma linear (b : Budget f c W H K D) :
    F y ≤ W * (∫ z, t z ∂μ) + (K + D) * (∫ z, t z ^ 2 ∂μ) := by
  have h := r.isolated (s := 0) (.inl rfl)
  simp only [zero_smul] at h
  obtain ⟨x, hx, he, hi, hl⟩ := h
  have it := r.integrable.const_mul W
  have ik := r.integrable_sq.const_mul (K + D)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add it ik]
  refine hx.isolate f 0 (fun z => t z • c) he hi hl _ (it.add ik) ?_
  filter_upwards [r.mem] with z hz
  exact b.linear_bound hz

end RotorMix

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
