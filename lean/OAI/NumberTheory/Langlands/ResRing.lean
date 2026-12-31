module

public import OAI.NumberTheory.Langlands.Uniformizer
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Truncated residue rings
-/

@[expose] public noncomputable section

open IsLocalRing

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Residue ring at depth `n`. -/
abbrev ResRing (n : ℕ) := (integers K) ⧸ (maximalIdeal (integers K) ^ n)

/-- Reduction to the residue ring at depth `n`. -/
def integers.reduce (n : ℕ) : integers K →+* ResRing K n :=
  Ideal.Quotient.mk _

theorem ResRing.card (n : ℕ) : Nat.card (ResRing K n) = resCard K ^ n := by
  exact cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)

instance ResRing.instFinite (n : ℕ) : Finite (ResRing K n) := by
  apply Nat.finite_of_card_ne_zero
  rw [ResRing.card]
  exact pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_resCard K)))

instance ResRing.instNontrivial (n : ℕ) [NeZero n] : Nontrivial (ResRing K n) := by
  apply Finite.one_lt_card_iff_nontrivial.mp
  rw [ResRing.card]
  exact one_lt_pow₀ (one_lt_resCard K) (NeZero.ne _)

namespace integers

omit [LocalFld K] in
theorem reduce_surjective (n : ℕ) : Function.Surjective (reduce K n) :=
  Ideal.Quotient.mk_surjective

variable {K}

theorem reduce_eq_iff {n : ℕ} {x y : integers K} :
    reduce K n x = reduce K n y ↔ (n : WithTop ℤ) ≤ ord K ((x : K) - y) :=
  Ideal.Quotient.eq.trans mem_maximalIdeal_pow

theorem reduce_eq_iff_dist {n : ℕ} {x y : integers K} :
    reduce K n x = reduce K n y ↔ dist x y ≤ ‖(uniformizer K : K)‖ ^ n := by
  rw [reduce_eq_iff, ← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord,
    ordRadius_natCast, ← dist_eq_norm]
  rfl

variable (K) in
theorem isLocallyConstant_reduce (n : ℕ) : IsLocallyConstant (reduce K n) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun _ =>
    Metric.eventually_nhds_iff.mpr
      ⟨_, pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _, fun _ h =>
        reduce_eq_iff_dist.mpr h.le⟩


theorem eq_of_reduce_eq {x y : integers K} (h : ∀ n : ℕ, 0 < n → reduce K n x = reduce K n y) :
    x = y := by
  by_contra hne
  have hu := norm_uniformizer_lt_one K
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hne) hu
  have h' := reduce_eq_iff_dist.mp (h (n+1) (Nat.succ_pos _))
  exact hn.not_ge <| h'.trans (pow_le_pow_of_le_one (norm_nonneg _) hu.le (Nat.le_succ _))

end integers

end OAI.NumberTheory.Langlands
