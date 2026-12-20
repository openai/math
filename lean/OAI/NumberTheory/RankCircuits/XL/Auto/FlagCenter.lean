module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Flag
public import OAI.NumberTheory.RankCircuits.XL.Auto.Center

/-!
# Mira plus center
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma units_of_flag {q : Primes} {n : ℕ} (hn : n ≠ 0)
    {k : Kq q} (h : k ∈ flag q n) : IsUnit k.a ∧ IsUnit k.d := by
  have hc : (Kq.res q n k).c = 0 := h
  rw [← isUnit_residue q n hn k.a, ← isUnit_residue q n hn k.d]
  change IsUnit (Kq.res q n k).a ∧ IsUnit (Kq.res q n k).d
  have := (Kq.res q n k).unit
  rwa [hc, mul_zero, sub_zero, IsUnit.mul_iff] at this

lemma flagOne_sup_center (q : Primes) (n : ℕ) :
    flagOne q n ⊔ Subgroup.center _ = flag q n := by
  by_cases hn : n = 0
  · simp [hn]
  refine le_antisymm (sup_le (flagOne_le_flag ..) ?_) ?_
  · intro k hk
    obtain ⟨u,rfl⟩ := (GL2.mem_center k).mp hk
    exact scalar_mem_flag ..
  · intro k hk
    let d := (units_of_flag hn hk).2.unit
    have m : GL2.scalar d⁻¹ * k ∈ flagOne q n := by
      have e : (↑(d⁻¹) : ℤ_[q]) * k.d = 1 := Units.inv_mul d
      rw [mem_flagOne]
      simp only [GL2.mul_c, GL2.mul_d, GL2.scalar_c, GL2.scalar_d, zero_mul, zero_add, e]
      simp [(mem_flag ..).mp hk]
    rw [← (flagOne q n ⊔ Subgroup.center _).mul_mem_cancel_left
      (show GL2.scalar d⁻¹ ∈ _ from Subgroup.mem_sup_right (GL2.scalar_mem_center _))]
    exact Subgroup.mem_sup_left m

end OAI.NumberTheory.RankCircuits.XL.Auto
