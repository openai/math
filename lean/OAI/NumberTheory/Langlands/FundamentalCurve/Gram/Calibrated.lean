module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Signed
public import Mathlib.Probability.Independence.Integration

/-!
# Calibrated scores on independent rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

open ProbabilityTheory

variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {μ : Measure Ω} {ν : Measure Ψ} {a : ℝ}

theorem integral_pull {X : Ω → Ψ} (h : MeasurePreserving X μ ν)
    (f : Ψ → ℝ) (hf : AEStronglyMeasurable f ν) :
    (∫ w, f (X w) ∂μ) = ∫ w, f w ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

theorem Calibrated.comp {g T : Ψ → Triple} (h : Calibrated a ν g T)
    {X : Ω → Ψ} (hX : MeasurePreserving X μ ν) :
    Calibrated a μ (g ∘ X) (T ∘ X) where
  meas_g := h.meas_g.comp hX.measurable
  meas_T := h.meas_T.comp hX.measurable
  second_g i := (h.second_g i).comp_measurePreserving hX
  finite_T := h.finite_T.subset (range_comp_subset_range ..)
  mean_g i := (integral_pull hX _ (h.second_g i).aestronglyMeasurable).trans (h.mean_g i)
  mean_T i := (integral_pull hX _
    ((measurable_pi_apply i).comp h.meas_T).aestronglyMeasurable).trans (h.mean_T i)
  det := (integral_pull hX (fun w => form 1 (T w)) (by
    have := h.meas_T
    unfold form
    fun_prop)).trans h.det
  covar i j := (integral_pull hX (fun w => g w i * T w j) (by
    have hg := h.meas_g
    have hT := h.meas_T
    fun_prop)).trans (h.covar i j)

theorem Calibrated.memLp_T [IsFiniteMeasure μ] {g T : Ω → Triple} (h : Calibrated a μ g T)
    (p : ENNReal) (i) : MemLp (fun w => T w i) p μ := by
  obtain ⟨C,hC⟩ :=
    (h.finite_T.image (fun t => t i)).isBounded.exists_norm_le
  exact .of_bound ((measurable_pi_apply i).comp h.meas_T).aestronglyMeasurable C
    (.of_forall fun w => hC _ ⟨_, mem_range_self w, rfl⟩)

theorem integral_det {T : Ω → Triple}
    (h : ∀ i, MemLp (fun w => T w i) 2 μ) :
    (∫ w, form 1 (T w) ∂μ) =
      (∫ w, T w 0 * T w 1 ∂μ) - (∫ w, T w 2 * T w 2 ∂μ) := by
  simp only [form, one_mul, pow_two]
  exact integral_sub ((h 0).integrable_mul (h 1)) ((h 2).integrable_mul (h 2))


variable {I : Type} [Fintype I]

private theorem integral_dot {f g : I → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    (hg : ∀ i, MemLp (g i) 2 μ) (hz : ∀ i, ∫ w, g i w ∂μ = 0)
    (hi : Pairwise fun i j => IndepFun (f i) (g j) μ) :
    (∫ w, (∑ i, f i w) * (∑ i, g i w) ∂μ) = ∑ i, ∫ w, f i w * g i w ∂μ := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    case hf => exact fun j _ => (hf i).integrable_mul (hg j)
    refine Fintype.sum_eq_single i fun j hj => ?_
    rw [(hi (Ne.symm hj)).integral_fun_mul_eq_mul_integral (hf i).aestronglyMeasurable (hg j).aestronglyMeasurable, hz, mul_zero]
  · exact fun i _ => integrable_finsetSum _ fun j _ => (hf i).integrable_mul (hg j)

/-- The calibrated moments add on independent rows. -/
theorem calibrated_sum [IsFiniteMeasure μ] {g T : I → Ω → Triple}
    (h : ∀ i, Calibrated a μ (g i) (T i))
    (hi : Pairwise fun i j =>
      IndepFun (fun w => (g i w, T i w)) (fun w => (g j w, T j w)) μ) :
    Calibrated (a * Fintype.card I) μ (fun w => ∑ i, g i w) (fun w => ∑ i, T i w) := by
  have mg (p) (i) := (h i).second_g p
  have mt (p) (i) := (h i).memLp_T 2 p
  have zt (p) (i) := (h i).mean_T p
  have proj (q : Fin 3) : Measurable (fun p : Triple × Triple => p.2 q) := by fun_prop
  constructor
  · exact Finset.measurable_fun_sum _ fun i _ => (h i).meas_g
  · exact Finset.measurable_fun_sum _ fun i _ => (h i).meas_T
  · intro p
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ fun i _ => mg p i
  · refine ((Set.Finite.pi' fun i => (h i).finite_T).image (fun f => ∑ i, f i)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨fun i => T i w, fun i => ⟨_, rfl⟩, rfl⟩
  · intro p
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => (h i).mean_g p
    · exact fun i _ => (mg p i).integrable (by norm_num)
  · intro p
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => zt p i
    · exact fun i _ => (mt p i).integrable (by norm_num)
  · rw [integral_det]
    · have t (p q) := integral_dot (mt p) (mt q) (zt q)
        (fun _ _ hne => (hi hne).comp (proj p) (proj q))
      simp only [Finset.sum_apply]
      rw [t, t, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← integral_det ((h i).memLp_T 2)]
      exact (h i).det
    · intro p
      simp only [Finset.sum_apply]
      exact memLp_finsetSum _ fun i _ => mt p i
  · intro p q
    simp only [Finset.sum_apply]
    have pe : Measurable (fun b : Triple × Triple => b.1 p) := by fun_prop
    rw [integral_dot (mg p) (mt q) (zt q) (fun _ _ hne => (hi hne).comp pe (proj q))]
    simp only [show ∀ i, _ from fun i => (h i).covar p q, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
