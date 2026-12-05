module

public import OAI.Yamabe.MomentMap.Representation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

namespace OAI

@[expose] public section

/-!
# Compactness argument for the companion moment

For the curvature gap argument in the companion paper, we isolate as a
hypothesis that the concrete moment vanishes only at the origin.
-/

namespace Yamabe.MomentMap

open Complex Finset
open scoped ComplexConjugate
noncomputable section

abbrev Target := Axis → ℝ × ℂ

def moment (v : CoefficientSpace) : Target := fun i => (realMoment v i, complexMoment v i)

def targetSq (x : Target) : ℝ := ∑ i, ((x i).1 ^ 2 + Complex.normSq (x i).2)

theorem targetSq_moment : targetSq ∘ moment = momentSq := rfl

theorem momentSq_nonneg (v : CoefficientSpace) : 0 ≤ momentSq v :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)

theorem momentSq_eq_zero (v : CoefficientSpace) : momentSq v = 0 ↔ moment v = 0 := by
  constructor
  · intro h
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
      add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))).mp h i (mem_univ _)
    obtain ⟨hm, hn⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (realMoment v i))
      (Complex.normSq_nonneg (complexMoment v i))).mp hi
    exact Prod.ext (sq_eq_zero_iff.mp hm) (Complex.normSq_eq_zero.mp hn)
  · intro h
    change targetSq (moment v) = 0
    simp [h, targetSq]

theorem normSq_nonneg (v : CoefficientSpace) : 0 ≤ normSq v :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem normSq_eq_zero (v : CoefficientSpace) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h i (mem_univ _))
  · rintro rfl
    simp [normSq]

@[fun_prop] theorem continuous_normSq : Continuous normSq := by
  unfold normSq
  fun_prop

@[fun_prop] theorem continuous_targetSq : Continuous targetSq := by
  unfold targetSq
  fun_prop

@[fun_prop] theorem continuous_act (T : LieCoordinates) : Continuous (act T) := by
  apply continuous_pi
  rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [act, doublet, triplet] <;> fun_prop

@[fun_prop] theorem continuous_J : Continuous J := by
  apply continuous_pi
  rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> simp only [J] <;> fun_prop

theorem continuous_moment : Continuous moment := by
  unfold moment realMoment complexMoment omega pairing
  fun_prop

theorem continuous_momentSq : Continuous momentSq :=
  continuous_targetSq.comp continuous_moment

theorem act_smul (a : ℝ) (T : LieCoordinates) (v : CoefficientSpace) : act T
    (a • v) = a • act T v := by
  funext i
  rcases i with ⟨b, c, d⟩ | ⟨b, c, d⟩ <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [act, doublet, triplet, Complex.real_smul] <;> ring

theorem J_smul (a : ℝ) (v : CoefficientSpace) : J (a • v) = a • J v := by
  funext i
  rcases i with ⟨b, c, d⟩ | ⟨b, c, d⟩ <;>
    simp only [J, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal] <;> ring

theorem pairing_smul (a : ℝ) (v w : CoefficientSpace) :
    pairing (a • v) (a • w) = (a : ℂ) ^ 2 * pairing v w := by
  simp only [pairing, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem normSq_smul (a : ℝ) (v : CoefficientSpace) : normSq (a • v) = a ^ 2 * normSq v := by
  simp only [normSq, Pi.smul_apply, Complex.real_smul, map_mul, Complex.normSq_ofReal, mul_sum,
    pow_two]

theorem realMoment_smul (a : ℝ) (v : CoefficientSpace) (i : Axis) : realMoment
    (a • v) i = a ^ 2 * realMoment v i := by
  simp [realMoment, act_smul, pairing_smul, ← Complex.ofReal_pow]

theorem n_smul (a : ℝ) (v : CoefficientSpace) (i : Axis) : complexMoment (a • v) i =
    (a : ℂ) ^ 2 * complexMoment v i := by
  simp [complexMoment, omega, act_smul, J_smul, pairing_smul]
  ring

theorem momentSq_smul (a : ℝ) (v : CoefficientSpace) : momentSq (a • v) = a ^ 4 * momentSq v := by
  simp only [momentSq, realMoment_smul, n_smul, map_mul, map_pow, Complex.normSq_ofReal, mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- Algebraic nonvanishing on the full twenty-dimensional representation. -/
def Nonvanishing : Prop := ∀ v, moment v = 0 → v = 0

/-- The norm on the ambient function space is the sup norm. -/
theorem sup_norm_bound (v : CoefficientSpace) : ‖v‖ ≤ normSq v + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by linarith [normSq_nonneg v])]
  intro i
  have hi : Complex.normSq (v i) ≤ normSq v :=
    single_le_sum (fun k _ => Complex.normSq_nonneg (v k)) (mem_univ _)
  rw [Complex.normSq_eq_norm_sq] at hi
  nlinarith only [hi, sq_nonneg (‖v i‖ - 1/2)]

/-- Compactness is for the Euclidean sphere of the coefficient representation. -/
theorem compact_unit : IsCompact {v | normSq v = 1} := by
  refine (isCompact_closedBall (0 : CoefficientSpace) 2).of_isClosed_subset
    (isClosed_eq continuous_normSq continuous_const) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  change normSq v = 1 at hv
  linarith only [hv, sup_norm_bound v]

/-- An attained strictly positive constant, uniform on the representation. -/
theorem coercivity_of_nonvanishing (hn : Nonvanishing) :
    ∃ a : ℝ, 0 < a ∧ (∃ v, normSq v = 1 ∧ momentSq v = a ^ 2) ∧
      ∀ v, a ^ 2 * normSq v ^ 2 ≤ momentSq v := by
  obtain ⟨w, hw, hm⟩ := compact_unit.exists_isMinOn
    ⟨referenceVector, calibrated_star.1⟩ continuous_momentSq.continuousOn
  change normSq w = 1 at hw
  have hmpos : 0 < momentSq w := by
    refine lt_of_le_of_ne (momentSq_nonneg w) ?_
    intro he
    have hwz := hn w ((momentSq_eq_zero w).mp he.symm)
    have := (normSq_eq_zero w).mpr hwz
    linarith
  refine ⟨Real.sqrt (momentSq w), Real.sqrt_pos.mpr hmpos, ?_, ?_⟩
  · exact ⟨w, hw, (Real.sq_sqrt hmpos.le).symm⟩
  intro v
  rw [Real.sq_sqrt hmpos.le]
  by_cases h : normSq v = 0
  · simpa [h] using momentSq_nonneg v
  have hv : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm h)
  let t := Real.sqrt (normSq v)
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have ht2 : t ^ 2 = normSq v := Real.sq_sqrt hv.le
  have hu : normSq (t⁻¹ • v) = 1 := by rw [normSq_smul, inv_pow, ht2, inv_mul_cancel₀ h]
  have he : momentSq w ≤ momentSq (t⁻¹ • v) := hm hu
  calc
    _ = t ^ 4 * momentSq w := by rw [← ht2]; ring
    _ ≤ t ^ 4 * momentSq (t⁻¹ • v) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = momentSq v := by rw [← momentSq_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]

theorem proper_of_nonvanishing (hn : Nonvanishing) : IsProperMap moment := by
  obtain ⟨a, ha, _, h⟩ := coercivity_of_nonvanishing hn
  apply isProperMap_of_comp_of_t2 continuous_moment continuous_targetSq
  rw [targetSq_moment, isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_momentSq, ?_⟩
  intro K hK
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine (isCompact_closedBall (0 : CoefficientSpace) (2 + b / a ^ 2)).of_isClosed_subset
    (hK.isClosed.preimage continuous_momentSq) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hv' : normSq v ^ 2 ≤ b / a ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ha), mul_comm]
    exact (h v).trans (hb hv)
  nlinarith only [hv', sup_norm_bound v, sq_nonneg (normSq v - 1/2)]

end
end Yamabe.MomentMap

end

end OAI
