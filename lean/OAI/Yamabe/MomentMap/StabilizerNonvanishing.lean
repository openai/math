module

public import OAI.Yamabe.MomentMap.StabilizerDiagonal

namespace OAI

@[expose] public section

/-!
# Global nonvanishing and properness of the companion moment

We prove that the companion moment vanishes only at the origin
by maximizing the dimension of the diagonal infinitesimal stabilizer among
hypothetical nonzero zeros. Rank-nullity gives an additional Hermitian
stabilizer. Diagonalizing its nonzero off-diagonal components successively
preserves the old diagonal stabilizer and produces a strictly larger one.

This argument yields the constant in the companion paper’s curvature gap
estimate. The classification of the three calibrated orbits is a separate question.
-/

namespace Yamabe.MomentMap

namespace Stabilizer

open Complex Function Finset
noncomputable section
open Classical

/-- Diagonalize the off-diagonal components in the finite set s. -/
theorem enlarge (t : DiagonalSpace) (s : Finset (Fin 3))
    (v : CoefficientSpace) (hv : moment v = 0) (hne : v ≠ 0) (ht : t ≤ stabilizer v)
    (z : Diagonal) (u : OffDiagonal) (hu : central t u) (huz : u ≠ 0)
    (hact : act (hermitian z u) v = 0) (hs : ∀ k, k ∉ s → u k = 0) :
    ∃ w : CoefficientSpace, moment w = 0 ∧ w ≠ 0 ∧ t < stabilizer w := by
  induction s using Finset.induction_on generalizing v z u with
  | empty =>
    exact (huz (funext fun k => hs k (by simp))).elim
  | @insert k s hks ih =>
    by_cases hk : u k = 0
    · apply ih v hv hne ht z u hu huz hact
      intro i hi
      by_cases e : i = k
      · simpa [e] using hk
      · exact hs i (by simp [e, hi])
    have hkf : k ∈ freeFactors t := by
      by_contra he
      exact hk (hu k he)
    obtain ⟨r, g, hr, hrot⟩ := diagonalize z u k hk
    let w := turn k g v
    let d := update z k.castSucc r
    let e := update u k 0
    have hw : moment w = 0 := turn_moment_zero k g hv
    have hn : w ≠ 0 := turn_nonzero k g hne
    have ht' : t ≤ stabilizer w := turn_stabilizer k g v t hkf ht
    have hact' : act (hermitian d e) w = 0 := by
      rw [← hrot, conjugate_act, hact, turn_zero]
    by_cases he : e = 0
    · rw [he, hermitian_zero, ← mem_stabilizer] at hact'
      refine ⟨w, hw, hn, lt_of_le_of_ne ht' ?_⟩
      intro heq
      have hh : d ∈ t := heq.symm ▸ hact'
      have hz := (mem_filter.mp hkf).2 d hh
      simp only [d, update_self] at hz
      exact hr.ne' hz
    · have hec : central t e := by
        intro i hi
        have hik : i ≠ k := by rintro rfl; exact hi hkf
        simpa [e, hik] using hu i hi
      apply ih w hw hn ht' d e hec he hact'
      intro i hi
      by_cases hik : i = k
      · simp [e, hik]
      · simpa [e, hik] using hs i (by simp [hik, hi])

theorem larger_stabilizer {v : CoefficientSpace} (hv : moment v = 0) (hne : v ≠ 0) :
    ∃ w : CoefficientSpace, moment w = 0 ∧ w ≠ 0 ∧ stabilizer v < stabilizer w := by
  obtain ⟨z, u, hu, huz, hact⟩ := extra_kernel hv hne
  exact enlarge (stabilizer v) univ v hv hne le_rfl z u hu huz hact (by simp)

theorem stabilizer_rank_le (v : CoefficientSpace) : Module.finrank ℝ (stabilizer v) ≤ 4 := by
  simpa [Diagonal, Module.finrank_fintype_fun_eq_card] using (stabilizer v).finrank_le

end
end Stabilizer

open Stabilizer

/-- The companion moment has no nonzero common zero. -/
theorem nonvanishing : Nonvanishing := by
  classical
  intro v hv
  by_contra hne
  let P (n : ℕ) := ∃ w : CoefficientSpace, moment w = 0 ∧ w ≠ 0 ∧ Module.finrank ℝ (stabilizer w) = n
  have hp : P (Module.finrank ℝ (stabilizer v)) := ⟨v, hv, hne, rfl⟩
  obtain ⟨w, hw, hn, hr⟩ := Nat.findGreatest_spec (stabilizer_rank_le v) hp
  obtain ⟨w', hw', hn', he⟩ := larger_stabilizer hw hn
  have hh := Submodule.finrank_lt_finrank_of_lt he
  have hp' : P (Module.finrank ℝ (stabilizer w')) := ⟨w', hw', hn', rfl⟩
  have hb := Nat.le_findGreatest (stabilizer_rank_le w') hp'
  omega

/-- An attained positive constant controls the full norm of every spinor. -/
theorem coercivity :
    ∃ a : ℝ, 0 < a ∧ (∃ v, normSq v = 1 ∧ momentSq v = a ^ 2) ∧
      ∀ v, a ^ 2 * normSq v ^ 2 ≤ momentSq v :=
  coercivity_of_nonvanishing nonvanishing

theorem proper_moment : IsProperMap moment := proper_of_nonvanishing nonvanishing

end Yamabe.MomentMap

end

end OAI
