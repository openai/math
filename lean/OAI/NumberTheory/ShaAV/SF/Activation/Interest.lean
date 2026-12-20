module

public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Activation.Interest

/- Modified from ShaFiniteness.Activation.Interest; see also credits in ShaFiniteness. -/

/-!
# Summing ramification errors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC ParamV Filter
open scoped BigOperators

namespace Activation
open Classical

variable {u : ParamV} {D : ActDataV u}
variable {M : Type} (q : ℚ) (S : SwitchV D.arena M)

@[money_unfold] def fringeV (u : ParamV) (q : ℚ) := scale q / u.P ^ (2*A)

def interestV (v : FinPlace D.K) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0 * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringeV u q else 0)

lemma interest_excV {v} (h : v.1 ∈ D.arena.exc) :
    interestV q S v = 6 * diffLog D.K v.1 * (5*C0 * scale q) := by
  rw [interestV, if_pos h]

lemma interest_unramV {v} (h : Unram D.K v.1) :
    interestV q S v = 0 := by
  rw [interestV, h.diffLog_eq, mul_zero, zero_mul]

lemma interest_hotV {v} (h : D.arena.Hot v.1) :
    interestV q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringeV u q else 0) := by
  simp [interestV, h.1, h]

def interestAV (D : ActDataV u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestBV (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

lemma expect_interestV (r) :
    (𝔼 v : FinEmb D.K r, interestV q S ⟨r,v⟩) =
      6 * interestAV D r * (5*C0 * scale q) + 6 * interestBV S r * fringeV u q := by
  by_cases h : D.arena.Hot r
  · simp only [interestV, interestAV, interestBV, if_neg h.1, h, true_and, if_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interestV, interestAV, interestBV, h]

lemma interest_sumV (I : Finset Nat.Primes) :
    ∑ v ∈ D.script.patch I, D.script.wt v * interestV q S v ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestAV D r ≤ u.L ^ 2 := by
    unfold interestAV
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans D.arena.exc_cost
  have hb : ∑ r ∈ I, interestBV S r ≤ u.P ^ A := by
    unfold interestBV
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_
      (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg ((diffLog D.K r) * ·) (Finset.expect_congr rfl fun v _ => ?_)
    by_cases h : S.Involved v
    · exact (if_pos h).trans (if_pos (show ∃ i σ τ, _ from h)).symm
    · exact (if_neg h).trans (if_neg (show ¬∃ i σ τ, _ from h)).symm
  rw [D.script.patch_sum]
  simp_rw [expect_interestV, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine le_trans (b := 6 * u.L ^ 2 * (5*C0 * scale q) + 6 * u.P ^ A * fringeV u q) ?_ ?_
  · gcongr <;> money
  · money

end Activation
end OAI.NumberTheory.ShaFiniteness
