module

public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.ParamFamily.Basic
import OAI.NumberTheory.Langlands.Param.Artin

/-!
# Comparing conductors of tensors

Parameters need not be unitary.
-/

public section

namespace OAI.NumberTheory.Langlands.ParamFamily

open _root_.NumberField Filter

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type*}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
  {P P' Q : ParamFamily F W}

private lemma log_discr : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma log_nonneg (P : ParamFamily F W) : 0 ≤ P.logConductor :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) log_discr)
    (finsum_nonneg fun v ↦ mul_nonneg (P.finite v).artin_nonneg v.logNorm_pos.le)

private lemma log_sum (s : Finset (FinPlace F)) (hs : ∀ v ∉ s, (P.finite v).artin = 0) :
    P.logConductor = P.dim * Real.log |(discr F : ℝ)| + ∑ v ∈ s, (P.finite v).artin * v.logNorm := by
  unfold logConductor
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  intro v hv
  by_contra h
  exact hv <| by dsimp only; rw [hs v h, zero_mul]

theorem abs_logConductor_mul_sub_le (hd : P.CompatibleDim) (hd' : Q.CompatibleDim)
    (hp : P.AlmostUnramified) (hq : Q.AlmostUnramified) :
    |(P * Q).logConductor - P.dim * Q.logConductor| ≤ Q.dim * P.logConductor := by
  have he : ∀ᶠ v in cofinite, (P.finite v).artin = 0 ∧ (Q.finite v).artin = 0 ∧
      ((P * Q).finite v).artin = 0 := by
    filter_upwards [hp, hq] with v pv qv
    exact ⟨pv.artin, qv.artin, by rw [finite_mul, pv.artin_mul, qv.artin, mul_zero]⟩
  have ex (p : FinPlace F → Prop) (h : ∀ᶠ v in cofinite, p v) :
      ∃ s : Finset (FinPlace F), ∀ v ∉ s, p v := by
    have hf : {v | ¬ p v}.Finite := h
    exact ⟨hf.toFinset, fun v hv ↦ Classical.byContradiction fun hn ↦ hv (hf.mem_toFinset.mpr hn)⟩
  obtain ⟨s, hs⟩ := ex _ he
  rw [log_sum s fun v hv ↦ (hs v hv).2.2, log_sum s fun v hv ↦ (hs v hv).2.1,
    log_sum s fun v hv ↦ (hs v hv).1, dim_mul, Nat.cast_mul, mul_add, mul_add,
    mul_assoc, add_sub_add_left_eq_sub]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) log_discr)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun v _ ↦ ?_
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos v.logNorm_pos, finite_mul,
    ← hd.finite v, ← hd'.finite v, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Param.abs_artin_mul_sub_le ..) v.logNorm_pos.le

theorem exists_bound_conductor_div (hd : P.CompatibleDim) (hd' : P'.CompatibleDim)
    (hp : P.AlmostUnramified) (hp' : P'.AlmostUnramified) (h : P.dim = P'.dim) (n : ℕ) :
    ∃ C : ℝ, ∀ Q : ParamFamily F W, Q.CompatibleDim → Q.AlmostUnramified → Q.dim ≤ n →
      (P * Q).euler.conductor / (P' * Q).euler.conductor ≤ C := by
  refine ⟨Real.exp (n * (P.logConductor + P'.logConductor)), fun Q q hq qn ↦ ?_⟩
  rw [← Real.log_le_log_iff (div_pos (EulerData.conductor_pos _) (EulerData.conductor_pos _))
    (Real.exp_pos _), Real.log_exp, Real.log_div (EulerData.conductor_pos _).ne'
      (EulerData.conductor_pos _).ne', log_euler_conductor, log_euler_conductor]
  apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast qn : (Q.dim : ℝ) ≤ n)
    (add_nonneg (log_nonneg _) (log_nonneg _)))
  have a := (abs_le.mp (abs_logConductor_mul_sub_le hd q hp hq)).2
  have b := (abs_le.mp (abs_logConductor_mul_sub_le hd' q hp' hq)).1
  rw [h] at a
  rw [mul_add]
  linarith only [a, b]

end OAI.NumberTheory.Langlands.ParamFamily
