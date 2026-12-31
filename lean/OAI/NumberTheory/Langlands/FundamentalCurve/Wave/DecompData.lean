module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.FourierUnit

/-! Entering Wave APIs from representation-theoretic multiplicity data (fc:flow:spectrum). -/

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

private lemma grow (μ : Measure ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ T, μ (Icc T (T + 1)) ≤ ENNReal.ofReal (C * Real.log (2 + |T|))) :
    HasUnitBound μ (fun t => Real.log (2 + |t|)) := by
  refine ⟨3 * C, by positivity, fun T => ?_⟩
  rw [← Icc_union_Icc_eq_Icc (sub_le_self T zero_le_one) (le_add_of_nonneg_right zero_le_one)]
  have h' := h (T - 1)
  rw [sub_add_cancel] at h'
  refine (measure_union_le ..).trans ((add_le_add h' (h T)).trans ?_)
  have l (x : ℝ) : 0 ≤ C * Real.log (2 + |x|) :=
    mul_nonneg hC (Real.log_nonneg (by linarith [abs_nonneg x]))
  rw [← ENNReal.ofReal_add (l _) (l _)]
  have a := abs_sub T 1
  rw [abs_one] at a
  have b : 2 + |T - 1| ≤ (2 + |T|) ^ 2 := by nlinarith [abs_nonneg T]
  have c := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) b) hC
  rw [Real.log_pow] at c
  norm_num only [Nat.cast_ofNat] at c
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma atomic (m : ℝ → ℕ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, (∑' u : Icc T (T + 1), (m u : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * Real.log (2 + |T|))) :
    ∃ μ : Measure ℝ, FrequencyBound μ ∧ ∀ t, μ {t} = m t := by
  let μ := Measure.sum (fun u => (m u : ℝ≥0∞) • Measure.dirac u)
  have mass {s} (hs : MeasurableSet s) :
      μ s = ∑' u : s, (m u : ℝ≥0∞) := by
    rw [Measure.sum_apply _ hs, tsum_subtype s (fun u => (m u : ℝ≥0∞))]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ s <;> simp [Measure.dirac_apply' _ hs, hu]
  obtain ⟨C, hC, f⟩ := h
  have g := grow μ C hC (fun T => (mass measurableSet_Icc).trans_le (f T))
  have := g.isLocallyFiniteMeasure
  have atom t : μ {t} = m t := by simp [mass (measurableSet_singleton t)]
  refine ⟨μ, ⟨g, ?_⟩, atom⟩
  intro t ht
  by_contra! p
  obtain ⟨s, ts, hs, h⟩ := exists_isOpen_lt_of_lt _ _ p
  refine ((Measure.mem_support_iff_forall _).mp ht s (hs.mem_nhds (ts rfl))).ne' ?_
  rw [mass hs.measurableSet, ENNReal.tsum_eq_zero]
  intro u
  have b := (measure_mono (singleton_subset_iff.mpr u.property)).trans_lt h
  rw [atom] at b
  norm_cast at b ⊢
  omega

/-- Wave *data* for using Flow APIs with representation-theoretic input only.
`D` is a unitary time decomposition, `bound` the absolute multiplicity bound
on unit intervals for each irrep. No claim to further properties of the wave here. -/
public theorem ofTimeDecomp {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    {H : HilbRep (TimeGroup K)} (unitary : H.Unitary)
    (D : H.TimeDecomp)
    (bound : ∀ ρ : UDual K, ∃ C : ℝ, 0 ≤ C ∧ ∀ T,
      (∑' u : Icc T (T + 1), (D.mult ⟨ρ, u⟩ : ℝ≥0∞)) ≤ ENNReal.ofReal (C * Real.log (2 + |T|))) :
    ∃ _ : Wave K, Realizes H ∧ (∀ ρ : UDual K, FrequencyBound (freq ρ)) ∧
      ∀ m : TimeMode K, freq m.1 {m.2} = D.mult m := by
  choose μ growth counts using fun ρ => atomic (fun u => D.mult ⟨ρ, u⟩) (bound ρ)
  let w : Wave K := ⟨0, 0, Function.extend UDual.char μ 0⟩
  have z ρ : freq ρ = μ ρ := UDual.char_injective.extend_apply ..
  have d m : freq m.1 {m.2} = D.mult m := by
    rw [z]
    exact counts _ _
  exact ⟨w, ⟨unitary, D, d⟩, fun ρ => (z ρ).symm ▸ growth ρ, d⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
