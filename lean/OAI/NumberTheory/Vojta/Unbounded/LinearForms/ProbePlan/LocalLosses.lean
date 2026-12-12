module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Matching
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open OAI.NumberTheory.Transcendence.Arith

/-- Remainder patterns. -/
abbrev Remainder (γ : Type) (E : ℕ) := {r : γ → Fin E // ∃ j, 0 < (r j).val}

/-- Axis (mass `E`) or remainder. We will add unit patterns later
as *extra* copies, used as "correction factors". -/
abbrev Pattern (γ : Type) (E : ℕ) := γ ⊕ Remainder γ E

variable {γ : Type} [DecidableEq γ] {E : ℕ}

def weights (e : Pattern γ E) (j : γ) : ℕ := match e with
  | .inl i => if i = j then E else 0
  | .inr r => (r.val j).val

lemma weights_le (e : Pattern γ E) (j) : weights e j ≤ E := by
  cases e with
  | inl i => simp only [weights]; split <;> simp
  | inr r => exact (r.val j).isLt.le

lemma weights_pos (hE : 0 < E) (e : Pattern γ E) : ∃ j, 0 < weights e j := by
  cases e with
  | inl i => exact ⟨i, by simpa [weights]⟩
  | inr r => exact r.property

variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}

omit [DecidableEq γ] in
private lemma exists_steps (v : FinPlace K) (ha : ∀ j, a j ≠ 0) (j : γ) :
    ∃ n : ℕ, lam a (.fin v) j = n * Real.log v.step := by
  let : Nonempty γ := ⟨j⟩
  obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
  have h := lam_nonneg ha (.fin v) j
  rw [lam, ← hi, Place.abv_fin, v.abv_eq_step (ha i), v.abv_eq_step (ha j),
    Real.log_zpow, Real.log_zpow, ← sub_mul, ← Int.cast_sub] at h ⊢
  generalize (_ - _ : ℤ) = z at *
  have hz : (0 : ℝ) ≤ z :=
    nonneg_of_mul_nonneg_left h (Real.log_pos v.one_lt_step)
  refine ⟨z.toNat, ?_⟩
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hz : 0 ≤ z)).symm

private lemma place_remainder (s : γ → Fin E) :
    ∃ c : Remainder γ E → ℕ, ∑ r, c r ≤ 1 ∧
      ∀ j, ∑ r, (r.val j).val * c r = (s j).val := by
  by_cases h : ∃ j, 0 < (s j).val
  · exact ⟨fun r => if r = ⟨s, h⟩ then 1 else 0, by simp, by simp [mul_ite]⟩
  · push Not at h
    exact ⟨0, by simp, fun j => by simp [(h j).antisymm (Nat.zero_le _)]⟩

private lemma split_mult (n : γ → ℕ) (hE : 0 < E) :
    ∃ m : Pattern γ E → ℕ, (∀ j, ∑ e, weights e j * m e = n j) ∧
      (∑ e, m e) * E ≤ (∑ j, n j) + E := by
  obtain ⟨c, hc, hc'⟩ := place_remainder fun j => (⟨n j % E, Nat.mod_lt _ hE⟩ : Fin E)
  refine ⟨Sum.elim (fun j => n j / E) c, fun j => ?_, ?_⟩
  · simpa [Fintype.sum_sum_type, weights, ite_mul, hc'] using Nat.div_add_mod (n j) E
  · rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _)
      (mul_le_of_le_one_left (Nat.zero_le E) hc)

/-- Each λ is a nonnegative combination with pattern multiplicities,
using simultaneous remainder assignments at finite places. -/
lemma allocate (ha : ∀ j, a j ≠ 0) (hE : 0 < E) (v : Place K) :
    ∃ D : Pattern γ E → ℝ, Splits E weights a v D ∧
      (¬ v.IsInf → ∀ e, ∃ x : K, v.abv x = Real.exp (-D e)) := by
  have hE' : 0 < (E : ℝ) := by positivity
  cases v with
  | inf v =>
    -- Use the axes
    refine ⟨Sum.elim (fun j => lam a (.inf v) j / E) (fun _ => 0),
      ⟨?_, ?_, ?_⟩, fun h => (h rfl).elim⟩
    · rintro (j|r)
      · exact div_nonneg (lam_nonneg ha _ _) hE'.le
      · exact le_rfl
    · simp [Fintype.sum_sum_type, localRad_inf, Finset.sum_div]
    · simp [Fintype.sum_sum_type, weights, ite_mul, mul_div_cancel₀ _ hE'.ne']
  | fin v =>
    by_cases h : ∀ i j, (Place.fin v).abv (a i) = (Place.fin v).abv (a j)
    · have h' (j) : lam a (.fin v) j = 0 := by
        let : Nonempty γ := ⟨j⟩
        obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
        rw [lam, ← hi, h i j, sub_self]
      exact ⟨0, ⟨by simp, by simp [h', localRad_eq_zero h], by simp [h']⟩,
        fun _ _ => ⟨1, by simp⟩⟩
    -- Can charge the radical here
    choose n hn using exists_steps v ha
    obtain ⟨m, hm, hbudget⟩ := split_mult n hE
    have hstep := Real.log_pos v.one_lt_step
    refine ⟨fun e => m e * Real.log v.step, ⟨fun e => by positivity, ?_, ?_⟩, ?_⟩
    · have hrad : localRad a (.fin v) = Real.log v.step :=
        (localRad_eq_step h).trans (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log v)
      have hbudget' : (∑ e, (m e : ℝ)) * E ≤ (∑ j, (n j : ℝ)) + E := by
        exact_mod_cast hbudget
      simp_rw [hrad, hn, ← Finset.sum_mul, ← sub_le_iff_le_add', le_div_iff₀ hE']
      linear_combination Real.log v.step * hbudget'
    · intro j
      rw [hn, ← hm, Nat.cast_sum, Finset.sum_mul]
      simp [mul_assoc]
    · intro _ e
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log v.step_pos,
        ← zpow_natCast, ← zpow_neg]
      exact v.exists_abv_eq_step_zpow _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
