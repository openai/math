module

public import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
public import OAI.NumberTheory.RankCircuits.Momentum.Theta
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Comparing finite and infinite temperature

The radial laws differ by an explicit finite defect measure. This gives
finite mass and positivity at the vector level as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

variable {x : ℝ}

lemma D_nonneg (h : 0 < x) : 0 ≤ D x := by
  refine le_of_tendsto D_atTop ?_
  filter_upwards [eventually_ge_atTop x] with y hy using D_anti h (h.trans_le hy) hy

def F (x : ℝ) : ℝ := if 0 < x then 1 - D x else 0

lemma tendsto_F {l : Filter ℝ} (h : ∀ᶠ x in l, 0 < x) {a : ℝ} (ha : Tendsto D l (𝓝 a)) :
    Tendsto F l (𝓝 (1 - a)) :=
  (tendsto_const_nhds.sub ha).congr' (by filter_upwards [h] with x hx; simp [F, hx])

lemma tendsto_F_zero {l : Filter ℝ} (h : ∀ᶠ x in l, x ≤ 0) : Tendsto F l (𝓝 0) :=
  tendsto_const_nhds.congr' (by filter_upwards [h] with x hx; simp [F,hx.not_gt])

def defectCDF : StieltjesFunction ℝ where
  toFun := F
  mono' := by
    intro x y h
    by_cases hx : 0 < x
    · rw [F, F, ite_eq_left hx, ite_eq_left (hx.trans_le h)]
      exact sub_le_sub_left (D_anti hx (hx.trans_le h) h) _
    · rw [F, F, ite_eq_right hx]
      split
      · exact sub_nonneg.mpr (D_le_one ‹_›)
      · exact le_rfl
  right_continuous' x := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [F, ite_eq_right h.not_gt]
      exact tendsto_F_zero (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
    · simpa [F] using tendsto_F (l := 𝓝[>] 0) self_mem_nhdsWithin D_atZero
    · rw [F, ite_eq_left h]
      exact tendsto_F (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h))
        (D_cont h).continuousWithinAt

lemma defectCDF_top : Tendsto defectCDF atTop (𝓝 1) := by
  change Tendsto F _ _
  simpa using tendsto_F (eventually_gt_atTop 0) D_atTop

lemma defectCDF_bot : Tendsto defectCDF atBot (𝓝 0) :=
  tendsto_F_zero (eventually_le_atBot 0)

instance : IsProbabilityMeasure defectCDF.measure := by
  constructor
  simp [defectCDF.measure_univ defectCDF_bot defectCDF_top]

lemma ae_pos_defect : ∀ᵐ x ∂defectCDF.measure, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  change defectCDF.measure (Iic 0) = 0
  rw [defectCDF.measure_Iic defectCDF_bot 0]
  change ENNReal.ofReal (F 0 - _) = _
  simp [F]

lemma defect_tail (h : 0 < x) :
    defectCDF.measure (Ioi x) = ENNReal.ofReal (D x) := by
  rw [defectCDF.measure_Ioi defectCDF_top]
  change ENNReal.ofReal (_ - F x) = _
  rw [F, ite_eq_left h, sub_sub_cancel]

end Theta

/-- Probability version of the radial defect. -/
def defectLaw (t : ℝ) : Measure ℝ :=
  Theta.defectCDF.measure.map ((t * √(2*π)) * ·)

instance (t) : IsProbabilityMeasure (defectLaw t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

variable {t x : ℝ}

lemma defectLaw_tail (ht : 0 < t) (hx : 0 < x) :
    defectLaw t (Ioi x) = ENNReal.ofReal (Theta.D (x / (t * √(2*π)))) := by
  rw [defectLaw, tail_map (by positivity), Theta.defect_tail (by positivity)]

lemma defectLaw_small (ht : 0 < t) (hx : 0 < x) (h : 2 ≤ t * √(2*π) / x) :
    defectLaw t (Iic x) ≤ ENNReal.ofReal (exp (-(t * √(2*π) / x))) := by
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    defectLaw_tail ht hx, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Theta.D_nonneg (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  simpa [inv_div] using Theta.D_error (show 0 < x / (t * √(2*π)) by positivity) (by rwa [inv_div])

instance : IsProbabilityMeasure intervalLaw := by
  constructor
  simp [intervalLaw]

lemma intervalLaw_eq : intervalLaw = volume.restrict (Ioo 0 1) := by
  rw [intervalLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

lemma intervalLaw_ae : ∀ᵐ u ∂intervalLaw, u ∈ Ioo 0 1 := by
  rw [intervalLaw_eq]
  exact ae_restrict_mem measurableSet_Ioo

@[fun_prop] lemma measurable_rayleigh : Measurable rayleigh := by unfold rayleigh; fun_prop

lemma rayleigh_pos {u} (hu : u ∈ Ioo 0 1) : 0 < rayleigh u :=
  sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) (log_neg hu.1 hu.2))

lemma rayleigh_lt {u} (hu : 0 < u) (hx : 0 < x) :
    x < rayleigh u ↔ u < exp (-(x^2)/2) := by
  rw [rayleigh, lt_sqrt hx.le, ← log_lt_iff_lt_exp hu]
  constructor <;> intro <;> linarith

def radius (t : ℝ) (n : ℕ) (u : ℝ) := t * rayleigh u / ((n:ℝ) + 1)

@[fun_prop] lemma measurable_radius (t) (n) : Measurable (radius t n) := by
  unfold radius; fun_prop

lemma radialLaw_eq (t) :
    radialLaw t = ENNReal.ofReal (2 / t) • Measure.sum fun n => intervalLaw.map (radius t n) :=
  rfl

instance (t) : SFinite (radialLaw t) := by rw [radialLaw_eq]; infer_instance

lemma radius_tail (ht : 0 < t) (hx : 0 < x) (n) :
    intervalLaw.map (radius t n) (Ioi x) =
      ENNReal.ofReal (Theta.f (x / (t * √(2*π))) n) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, intervalLaw_eq,
    Measure.restrict_apply (measurableSet_Ioi.preimage (measurable_radius ..))]
  set y := x * (n+1:ℝ) / t
  have yp : 0 < y := by unfold y; positivity
  have hf : Theta.f (x / (t * √(2*π))) n = exp (-(y^2)/2) := by
    rw [Theta.f, Theta.c]
    congr 1
    unfold y
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [hf, ← sub_zero (exp _), ← volume_Ioo]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
  rw [radius, lt_div_iff₀ (by positivity), ← div_lt_iff₀' ht]
  constructor
  · exact fun ⟨h,hu,_⟩ => ⟨hu,(rayleigh_lt hu yp).mp h⟩
  · exact fun ⟨hu,h⟩ => ⟨(rayleigh_lt hu yp).mpr h, hu,
      h.trans_le (exp_le_one_iff.mpr (by nlinarith))⟩

lemma radialLaw_tail (ht : 0 < t) (hx : 0 < x) :
    radialLaw t (Ioi x) =
      ENNReal.ofReal (2 / t * Theta.T (x / (t * √(2*π)))) := by
  rw [radialLaw_eq, Measure.smul_apply, Measure.sum_apply _ measurableSet_Ioi,
    smul_eq_mul, ENNReal.ofReal_mul (by positivity), Theta.T,
    ENNReal.ofReal_tsum_of_nonneg (Theta.f_nonneg _) (Theta.sum_f (by positivity)).summable]
  simp_rw [radius_tail ht hx]

lemma ae_pos_radialLaw (ht : 0 < t) : ∀ᵐ r ∂radialLaw t, 0 < r := by
  rw [radialLaw_eq]
  apply ae_pos_smul
  rw [ae_iff, Measure.sum_apply _ (show MeasurableSet {a : ℝ | ¬0 < a} from measurableSet_Ioi.compl)]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  rw [← ae_iff, ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [intervalLaw_ae] with u hu
  exact div_pos (mul_pos ht (rayleigh_pos hu)) (by positivity)

lemma homogeneousLaw_eq (ht : 0 < t) :
    homogeneousLaw = radialLaw t + ENNReal.ofReal t⁻¹ • defectLaw t := by
  refine eq_of_tail ae_pos_homogeneousLaw
    (ae_add_measure_iff.mpr ⟨ae_pos_radialLaw ht, ae_pos_smul _
      (ae_pos_map (by positivity) Theta.ae_pos_defect)⟩) ?_ ?_
  · intro x hx
    rw [homogeneousLaw_tail hx]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [Measure.add_apply, Measure.smul_apply, homogeneousLaw_tail hx,
      radialLaw_tail ht hx, defectLaw_tail ht hx, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (Theta.T_nonneg _))
        (mul_nonneg (by positivity) (Theta.D_nonneg (by positivity)))]
    congr 1
    rw [Theta.D, inv_div, scaleInv]
    field_simp; ring

lemma map_radialLaw {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (radialLaw t).map (a * ·) = ENNReal.ofReal a • radialLaw (a*t) := by
  refine eq_of_tail (ae_pos_map ha (ae_pos_radialLaw ht))
    (ae_pos_smul _ (ae_pos_radialLaw (mul_pos ha ht))) ?_ ?_
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha)]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha), Measure.smul_apply,
      radialLaw_tail (mul_pos ha ht) hx, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_ν {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (ν E t).map (a • ·) = ENNReal.ofReal a • ν E (a*t) := by
  rw [ν, map_blend E ha.ne', map_radialLaw ha ht, blend_smul, ν]

/-- Defect in momentum measure. -/
def defect (t : ℝ) : Measure E :=
  ENNReal.ofReal t⁻¹ • blend E (defectLaw t)

lemma blend_add (μ ρ : Measure ℝ) [SFinite μ] [SFinite ρ] :
    blend E (μ + ρ) = blend E μ + blend E ρ := by
  unfold blend
  rw [Measure.prod_add, Measure.map_add _ _ (by fun_prop), Measure.restrict_add]

lemma Λ_eq (ht : 0 < t) : Λ E = ν E t + defect E t := by
  rw [Λ_eq_blend, homogeneousLaw_eq ht, blend_add, blend_smul, defect, ν]

lemma defect_univ_le (t) : defect E t univ ≤ ENNReal.ofReal t⁻¹ := by
  rw [defect, Measure.smul_apply, blend, smul_eq_mul]
  apply mul_le_of_le_one_right bot_le
  apply le_trans (Measure.restrict_le_self _)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

instance (t) : IsFiniteMeasure (defect E t) :=
  ⟨(defect_univ_le E t).trans_lt ENNReal.ofReal_lt_top⟩

omit [BorelSpace E] in
lemma ν_of_nonpos (ht : t ≤ 0) : ν E t = 0 := by
  rw [ν, blend, radialLaw,
    ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num) ht)]
  simp

lemma ν_le_Λ (t) : ν E t ≤ Λ E := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [Λ_eq E ht]; intro s; rw [Measure.add_apply]; exact le_self_add
  · rw [ν_of_nonpos E ht]; exact bot_le

lemma ν_tail_lt_top (t) {s : ℝ} (hs : 0 < s) :
    ν E t {x | s < ‖x‖} < ∞ :=
  (ν_le_Λ E t _).trans_lt (Λ_tail_lt_top E hs)

instance (t) : SigmaFinite (ν E t) :=
  ⟨⟨⟨spanningSets (Λ E), fun _ => trivial,
    fun n => (ν_le_Λ E t _).trans_lt (measure_spanningSets_lt_top _ n),
    iUnion_spanningSets _⟩⟩⟩

end OAI.NumberTheory.RankCircuits.Momentum
