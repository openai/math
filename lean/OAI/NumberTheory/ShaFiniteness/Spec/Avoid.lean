module

public import OAI.NumberTheory.ShaFiniteness.Spec.Reduction
import OAI.NumberTheory.ShaFiniteness.Spec.Fresh

/-!
# Pole avoidance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

private lemma obstruction {G : Type*} [AddCommGroup G] {x y z : G}
    {m n : ℕ} (hp : m*n ≠ 0) (hy : m • y = 0)
    (hc : (addOrderOf x).Coprime (m*n))
    (hz : addOrderOf z < addOrderOf x) :
    n • (x+y+z) ≠ 0 := by
  intro h
  have u : (m*n) • y = 0 := by rw [mul_comm, mul_smul, hy, smul_zero]
  have e : (m*n) • x = -((m*n) • z) := by
    have t : (m*n) • (x+y+z) = 0 := by rw [mul_smul, h, smul_zero]
    rwa [smul_add, smul_add, u, add_zero, add_eq_zero_iff_eq_neg] at t
  apply hz.not_ge
  rw [← hc.addOrderOf_nsmul, e, addOrderOf_neg, addOrderOf_nsmul' z hp]
  exact Nat.div_le_self ..

variable (E : Geo) {q l l' : Nat.Primes} {B : ℕ} {x y z : Pt}

lemma grid_of_order {n : ℕ} (hx : addOrderOf x = n) : x ∈ grid n := by
  rw [mem_grid, ← hx, addOrderOf_nsmul_eq_zero]

private lemma avoid_single (hne : l ≠ l') (hq : q ≠ l) (h : 2 < l.val)
    (hx : addOrderOf x = l.val ^ B) (hy : addOrderOf y = l'.val ^ B)
    (e : Pad q) (hz : addOrderOf (red E e z) ≤ B) (k : ℕ) :
    E.rho (.fin e) ((2^k : ℕ) • (x+y+z)) = 1 := by
  refine (E.rho_le_one ..).eq_or_lt.resolve_right ?_
  rw [← red_eq_zero, map_nsmul, map_add, map_add]
  have ord := (red_order E e
    (fun hd => prime_not_dvd hq (q.property.dvd_of_dvd_pow hd)) (grid_of_order hx)).trans hx
  refine obstruction (m:=l'.val^B) (by exact NeZero.ne _) ?_ ?_ ?_
  · rw [← map_nsmul, mem_grid.mp (grid_of_order hy), map_zero]
  · rw [ord]
    exact ((l.property.coprime_iff_not_dvd.mpr (prime_not_dvd hne)).pow B B).mul_right
      ((l.property.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) h)).pow B k)
  · rw [ord]
    exact hz.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h.le _))

lemma avoid_pair (hne : l ≠ l') (h : 2 < l.val) (h' : 2 < l'.val)
    (hx : addOrderOf x = l.val ^ B) (hy : addOrderOf y = l'.val ^ B)
    (e : Pad q) (hz : addOrderOf (red E e z) ≤ B) (k : ℕ) :
    E.rho (.fin e) ((2^k : ℕ) • (x+y+z)) = 1 := by
  rcases eq_or_ne q l with rfl|hq
  · rw [add_comm x y]
    exact avoid_single E hne.symm hne h' hy hx e hz k
  · exact avoid_single E hne hq h hx hy e hz k

end OAI.NumberTheory.ShaFiniteness.Spec
