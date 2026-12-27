module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rational numbers integral outside one prime

Every element of `ℚ_[p]` can be approximated to arbitrary precision by a rational
number integral at all other primes. This is the one-prime step in gluing local
equations over the rationals.
-/

namespace OAI.NumberTheory.Padics

public section

open Filter Topology

/-- A rational number is an integer if it is integral at every finite prime. -/
theorem exists_intCast_of_forall_norm_le_one (r : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ‖(r : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, r = z := by
  suffices r.den = 1 from ⟨_, ((Rat.den_eq_one_iff _).mp this).symm⟩
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  have : Fact p.Prime := ⟨hp⟩
  have hu := PadicInt.isUnit_den _ (h p)
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast] at hu
  exact (Padic.norm_natCast_lt_one_iff.mpr hd).ne hu

theorem exists_rat_norm_sub_lt {p : ℕ} [hp : Fact p.Prime] (x : ℚ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℚ, ‖x - r‖ < ε ∧ ∀ (q : ℕ) [Fact q.Prime], q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have ht : Tendsto (fun n : ℕ => x * (p : ℚ_[p]) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (Padic.norm_p_lt_one (p := p))).const_mul x
  obtain ⟨n, hn⟩ := (ht.norm.eventually
    (ge_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))).exists
  let t : ℤ_[p] := ⟨x * p ^ n, hn⟩
  have hpos := norm_pos_iff.mpr (pow_ne_zero n hp0)
  obtain ⟨k, hk⟩ := PadicInt.denseRange_natCast.exists_dist_lt t (mul_pos hε hpos)
  rw [dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at hk
  refine ⟨k / (p : ℚ) ^ n, ?_, ?_⟩
  · push_cast
    rw [sub_div' (pow_ne_zero n hp0), norm_div, div_lt_iff₀ hpos]
    exact hk
  · intro q hq hne
    have hc := (Nat.coprime_primes hq.out hp.out).mpr hne
    push_cast
    rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.mpr hc, one_pow, div_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _

end

end OAI.NumberTheory.Padics
