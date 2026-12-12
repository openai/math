module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ExceptionalDegree
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Normalization
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Dehomogenization
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ProjectiveInvariance
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean

/-! Absolute abc for triples, as needed for C. -/

namespace OAI.NumberTheory.Vojta.Unbounded
open MvPolynomial HigherAbc

public theorem absoluteTriple_of_computableExceptionalDegree {D} (abc : ComputableExceptionalDegree 2 D) : AbsoluteTriple := by
  intro c hc u hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  have hc' : 1 + 1 / ((N + 1 : ℕ) : ℝ) ≤ c := by
    rw [Nat.cast_add_one]
    exact (lt_sub_iff_add_lt'.mp hN).le
  obtain ⟨P, hne, hp, _, bound⟩ := abc.2 (N + 1) (by omega)
  obtain ⟨C, h⟩ := bound u hu
  obtain ⟨q, hq, _, he⟩ := HigherAbc.slice (m := 1) le_rfl hne hp
  obtain ⟨L, hL⟩ := tripleBound hq
  let C' := max C (max L 0)
  refine ⟨C', fun E _ _ a hs nz => ?_⟩
  by_cases ok : aeval (a ∘ Fin.castSucc) P ≠ 0
  · exact (h E a hs nz ok).trans (add_le_add
      (mul_le_mul_of_nonneg_right hc' (radical_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos _ _).le))

  -- Bounded-height exception. Scale to first coordinate 1
  -- so that it's detected by q.
  let t := (a 0)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (nz _)
  have h0 : (t • a) 0 = 1 := inv_mul_cancel₀ (nz _)
  have hs' : ∑ i, (t • a) i = 0 := by simp only [Pi.smul_apply, ← Finset.smul_sum, hs, smul_zero]
  have hq0 : aeval ((t • a) ∘ Fin.succ ∘ Fin.castSucc) q = 0 := by
    refine (he E ((t • a) ∘ Fin.castSucc) h0).trans ?_
    rw [← not_ne_iff, avoid_smul_iff hp a ht]; exact ok
  have hC : max L 0 ≤ C' := le_max_right ..
  calc
    tupleHeight a ≤ L := by rw [← tupleHeight_smul a ht]; exact hL E _ h0 hs' hq0
    _ ≤ C' := (le_max_left ..).trans hC
    _ ≤ C' * cost u E :=
      le_mul_of_one_le_right ((le_max_right ..).trans hC) (one_le_cost E hu.le)
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (zero_lt_one.trans hc).le (radical_nonneg a))

end OAI.NumberTheory.Vojta.Unbounded
