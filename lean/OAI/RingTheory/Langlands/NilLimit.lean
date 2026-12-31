module

public import OAI.RingTheory.Langlands.NilLog
public import OAI.RingTheory.Langlands.LogLimit

/-!
# Passage from analytic to nilpotent logarithm

An evaluation of the analytic log on the open unit disc is compatible
with passage to nilpotent quotients even without continuity assumptions.
-/

public noncomputable section

namespace OAI.RingTheory.Langlands

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime] {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
include p

lemma pLog_tail_dvd {x : A} (hx : ‖x - 1‖ < 1) (n : ℕ) :
    (1 - x)^n ∣ pLog x - ∑ i ∈ Finset.range n, pLogTerm x i := by
  let r := ‖x - 1‖
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have h : Summable fun i : ℕ => ((i + n + 1 : ℕ) : ℝ) * r^(i+1) := by
    have h' := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      ((summable_geometric_of_norm_lt_one hr).mul_left (n : ℝ))
    simpa only [pow_one, ← add_mul, add_right_comm, Nat.cast_add] using
      (summable_nat_add_iff 1).mpr h'
  let f (i : ℕ) := -(((i+n+1 : ℕ) : ℚ_[p])⁻¹ • (1 - x)^(i+1))
  have hf : Summable f := by
    refine h.of_norm_bounded fun i => ?_
    rw [norm_neg, norm_smul]
    refine mul_le_mul (norm_padic_inv_natCast_le p _) ?_ (norm_nonneg _) (by positivity)
    exact (norm_pow_le' _ (Nat.succ_pos i)).trans_eq (by rw [norm_sub_rev])
  refine ⟨∑' i, f i, ?_⟩
  rw [pLog, ← (summable_pLogTerm p hx).sum_add_tsum_nat_add n, add_sub_cancel_left,
    ← hf.tsum_mul_left]
  refine tsum_congr fun i => ?_
  dsimp only [f]
  rw [pLogTerm_eq ℚ_[p], mul_neg, mul_smul_comm, ← pow_add]
  rw [Nat.add_comm i n, Nat.add_assoc]

lemma map_pLog_eq_nilLog {B : Type*} [CommRing B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (f : F) {x : A} (hx : ‖x - 1‖ < 1)
    (h : IsNilpotent (1 - f x)) : f (pLog x) = nilLog (f x) := by
  obtain ⟨n, hn⟩ := h
  have hd := map_dvd f (pLog_tail_dvd p hx n)
  rw [map_pow, map_sub, map_one, hn, zero_dvd_iff, map_sub, sub_eq_zero, map_sum] at hd
  rw [hd, nilLog_eq hn]
  exact Finset.sum_congr rfl fun i _ => map_pLogTerm _ _ _
    (isUnit_natCast_of_algebra ℚ_[p] _ (Nat.succ_ne_zero i))

end OAI.RingTheory.Langlands
