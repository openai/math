module

public import OAI.NumberTheory.Langlands.LocalFieldPolarCoordinates
public import OAI.NumberTheory.Langlands.LocalFieldReal
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-!
# Multiplicative Haar measure at archimedean places

Local time marginal is Lebesgue measure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory Set

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Archimedean local scale: time determines a unique positive real. -/
def localScale : Multiplicative ℝ →ₜ* Kˣ where
  toFun t := Units.mk0 (realHom K (Real.exp (-t.toAdd / absDegree K)))
    ((map_ne_zero _).mpr (Real.exp_ne_zero _))
  map_one' := by ext; simp
  map_mul' t u := by
    apply Units.ext
    change realHom K (Real.exp (-(t.toAdd + u.toAdd) / _)) = _ * _
    rw [neg_add, add_div, Real.exp_add, map_mul]
    rfl
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    ((isometry_realHom K).continuous.comp (continuous_toAdd.neg.div_const _).rexp)

theorem localScale_val (t : Multiplicative ℝ) :
    (localScale K t : K) = realHom K (Real.exp (-t.toAdd / absDegree K)) := rfl

@[simp]
theorem localTime_localScale (t : Multiplicative ℝ) :
    localTime K (localScale K t) = t := by
  have hd : (absDegree K : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos K).ne'
  apply Multiplicative.toAdd.injective
  rw [localTime_norm, localScale_val,
    (isometry_realHom K).norm_map_of_map_zero (map_zero _),
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel₀ _ hd, neg_neg]

theorem surjective_localTime : Function.Surjective (localTime K) :=
  fun t => ⟨_, localTime_localScale K t⟩

variable [MeasurableSpace K] [BorelSpace K]

theorem archPolar_preserving :
    MeasurePreserving (localPolar K (localScale K))
      (volume.prod (haarProb (localUnit K))) (mulHaar K) := by
  refine localPolar_preserving K _ (surjective_localPolar K _
    fun x => ⟨_, localTime_localScale K (localTime K x)⟩) volume ?_
  simp only [localTime_localScale]
  change volume (Icc (-1 / 2 : ℝ) (1 / 2)) = 1
  rw [Real.volume_Icc]
  norm_num

theorem localTime_preserving :
    MeasurePreserving (localTime K) (mulHaar K) volume := by
  have hm : Measurable (localTime K) := (localTime K).continuous.measurable
  refine ⟨hm, ?_⟩
  rw [← (archPolar_preserving K).map_eq,
    Measure.map_map hm (archPolar_preserving K).measurable]
  simp only [Function.comp_def, localTime_localPolar, localTime_localScale]
  simp

end OAI.NumberTheory.Langlands
