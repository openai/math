module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Supply
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contract
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Comparing at a single sign -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contract

open Filter MeasureTheory Gram
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {a β ε : ℝ} {g T : Ω → Mat3} {h : Ω → ℝ}
    {σ : Bool} {n : ℕ}
    (c : Calibrated a μ g T)

include c

lemma coeff_Lp (f : Mat3 → ℝ) :
    MemLp (fun w => f (T w)) ⊤ μ := by
  obtain ⟨r,hr⟩ := (c.finite_T.image f).isBounded.exists_norm_le
  refine MemLp.of_bound ?_ r (.of_forall fun w => hr _ ⟨_, Set.mem_range_self w,rfl⟩)
  have : Finite (Set.range T) := c.finite_T
  exact ((measurable_of_countable (fun x : Set.range T => f x.val)).comp
    (c.meas_T.subtype_mk (p := _) (h := Set.mem_range_self))).aestronglyMeasurable

omit [IsFiniteMeasure μ] in
lemma read_Lp (X : Test₂) :
    MemLp (fun w => read3 (g w) X) 2 μ :=
  (((c.second_g _).mul_const _).add ((c.second_g _).mul_const _)).add
    ((c.second_g _).mul_const _)

omit [IsFiniteMeasure μ] in
private lemma measure_upper (σ n) :
    ∃ d : ℝ≥0∞, d ≠ ⊤ ∧ salaryMeasure μ (signed σ n) T ≤ d • μ := by
  obtain ⟨r,hr⟩ := (c.finite_T.image (W σ n)).bddAbove
  refine ⟨ENNReal.ofReal r,ENNReal.ofReal_ne_top,?_⟩
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun w => ENNReal.ofReal_le_ofReal
    (hr ⟨_,Set.mem_range_self w,rfl⟩))

variable (terms : ∀ w, Terms β σ n (T w) ε)

include terms

private lemma measure_read (f : Ω → ℝ) :
    (∫ w, f w ∂(salaryMeasure μ (signed σ n) T)) =
       ∫ w, W σ n (T w) * f w ∂μ := by
  have hm := (coeff_Lp c (W σ n)).aemeasurable.ennreal_ofReal
  change ∫ w, f w ∂(μ.withDensity fun w => ENNReal.ofReal (W σ n (T w))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun w => by
    dsimp only
    rw [ENNReal.toReal_ofReal (zero_le_one.trans (terms w).bound), smul_eq_mul])

omit c [IsFiniteMeasure μ] in
private lemma measure_lower : μ ≤ salaryMeasure μ (signed σ n) T :=
  calc μ = μ.withDensity (fun _ => 1) := by rw [withDensity_const,one_smul]
       _ ≤ _ := withDensity_mono (.of_forall fun w =>
         ENNReal.one_le_ofReal.mpr (terms w).bound)

variable [ReactorAPI] (hi : Integrable h μ) (hn : ∀ᵐ w ∂μ, 0 ≤ h w)
    (p : Backed μ β g T h σ n)

include hi hn p

private lemma claim :
    Price β σ (salaryMeasure μ (signed σ n) T) (salary (signed σ n) g T h)
      (salaryCost μ β σ n g) := by
  obtain ⟨d,hd,le⟩ := measure_upper c σ n
  have : IsFiniteMeasure (salaryMeasure μ (signed σ n) T) :=
    ⟨lt_of_le_of_lt (le _) (by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top hd.lt_top (measure_lt_top ..))⟩
  have val w X : salary (signed σ n) g T h w X = _ :=
    net_read σ n (g w) (T w) (h w) X
  have lp X : MemLp (fun w => salary (signed σ n) g T h w X) 1 μ := by
    simp_rw [val]
    exact ((read_Lp c X).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).sub
      ((memLp_one_iff_integrable.mpr hi).fun_mul (coeff_Lp c (fun t => coef σ n t X)))
  refine ReactorAPI.compare p (fun X => memLp_one_iff_integrable.mp
    ((lp X).of_measure_le_smul hd le)) (fun w => dummy_eq _) ?_ ?_
  · apply MemLp.of_measure_le_smul hd le
    refine (read_Lp c (A σ)).mono ((lp _).aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    filter_upwards [hn] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..),Real.norm_eq_abs,val]
    exact max_le ((sub_le_self _ (mul_nonneg hw (terms w).low)).trans (le_abs_self _))
      (abs_nonneg _)
  · apply MemLp.of_measure_le_smul hd le
    refine (read_Lp c (B σ)).mono ((lp _).aestronglyMeasurable.neg.sup aestronglyMeasurable_const) ?_
    filter_upwards [hn] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..),Real.norm_eq_abs,val]
    refine max_le ?_ (abs_nonneg _)
    rw [neg_sub, sub_eq_add_neg]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hw (terms w).high)).trans
      (neg_le_abs _)

theorem wage_facts :
    MemLp (fun w => wage σ n (g w) (T w) (h w)) 2 μ ∧
    ∫ w, wage σ n (g w) (T w) (h w) ∂μ = 0 :=
  let r := claim c terms hi hn p
  ⟨(coeff_Lp c (W σ n)).fun_mul ((r.L2 (x false)).mono_measure (measure_lower terms)),
    (measure_read c terms _).symm.trans (r.mean (x false))⟩

omit c terms hi hn p [ReactorAPI] [IsFiniteMeasure μ] in
private lemma form_int (β : ℝ) (σ : Bool)
    (m : ∀ X, MemLp (fun w => read3 (g w) X) 2 μ) :
    Integrable (fun w => form β (g w)) μ := by
  have b : Integrable (fun w => bill β σ (read3 (g w))) μ :=
    by
      simp only [bill,pow_two]
      exact ((m _).integrable_mul (m _)).sub (((m _).integrable_mul (m _)).const_mul β)
  simp_rw [bill_eq] at b
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (by norm_num [lo] : lo^2 ≠ 0)) _).mp b

theorem excess_facts :
    Integrable (fun w => excess β σ n (g w) (T w) (h w)) μ ∧
    0 ≤ ∫ w, excess β σ n (g w) (T w) (h w) ∂μ := by
  let s w := net σ n (g w) (T w) (h w)
  have r := claim c terms hi hn p
  have low := (form_int β σ (read_Lp c)).const_mul ((n:ℝ)^2)
  have up : Integrable (fun w => W σ n (T w) * form β (s w)) μ :=
    memLp_one_iff_integrable.mp ((coeff_Lp c (W σ n)).fun_mul
      (memLp_one_iff_integrable.mpr
        (form_int β σ (g := s) fun X => (r.L2 X).mono_measure (measure_lower terms))))
  refine ⟨up.sub low,?_⟩
  have k := r.comparison
  simp only [salaryCost,map_add,dummy_eq,add_zero] at k
  change (n:ℝ)^2 * (∫ w, bill β σ (read3 (g w)) ∂μ) ≤ ∫ w, bill β σ (read3 (s w)) ∂_ at k
  simp_rw [bill_eq,integral_const_mul] at k
  rw [measure_read c terms, mul_left_comm] at k
  unfold excess
  rw [integral_sub up low, integral_const_mul, sub_nonneg]
  exact le_of_mul_le_mul_left k (by norm_num [lo])

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contract
