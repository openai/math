module

public import OAI.NumberTheory.ShaFiniteness.Pad.Contact

/-!
# Fibers in towers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

/-- Restriction of inertia orbits. -/
def restrict (_h : stab L e ≤ stab K e) (a : Orbit L e) : Orbit K e :=
  mk K a.out

lemma restrict_mk (g : inertia e) : restrict h (mk L g) = mk K g :=
  mk_eq.mpr (h (mk_eq.mp (mk_out (mk L g))))

lemma restrict_one : restrict h 1 = 1 := restrict_mk h 1

lemma restrict_smul (g : inertia e) (b : Orbit L e) :
    restrict h (g • b) = g • restrict h b := by
  rw [← mk_out b, smul_mk, restrict_mk, restrict_mk, smul_mk]

/-- Relative index. -/
def rel (L K : Amb) (e : Pad p) : ℕ :=
  (stab L e).relIndex (stab K e)

include h in
lemma rel_mul : rel L K e * idx K e = idx L e :=
  Subgroup.relIndex_mul_index h

variable [NumberField L]

include h in
lemma rel_pos : 0 < rel L K e :=
  Nat.pos_of_ne_zero (left_ne_zero_of_mul ((rel_mul h).trans_ne idx_pos.ne'))


def fiber (h : stab L e ≤ stab K e) (a : Orbit K e) : Finset (Orbit L e) :=
  Finset.univ.filter (fun b => restrict h b = a)

lemma mem_fiber {a : Orbit K e} {b : Orbit L e} :
    b ∈ fiber h a ↔ restrict h b = a := by simp [fiber]

lemma fiber_smul (g : inertia e) (b : Orbit L e) (a : Orbit K e) :
    b ∈ fiber h a ↔ g • b ∈ fiber h (g • a) := by
  rw [mem_fiber, mem_fiber, restrict_smul, smul_left_cancel_iff]

lemma smul_base (g : inertia e) : g • (1 : Orbit K e) = mk K g := by
  rw [← mk_one, smul_mk, mul_one]

variable [NumberField K]

lemma card_fiber (a : Orbit K e) : (fiber h a).card = rel L K e := by
  have hc (b : Orbit K e) : (fiber h b).card = (fiber h 1).card := by
    rw [← mk_out b, ← smul_base]
    exact (Finset.card_bijective _ (MulAction.bijective b.out)
      (fun i => fiber_smul h _ i 1)).symm
  have hsum : ∑ b, (fiber h b).card = idx L e := by
    simpa [fiber, card_orbit] using Finset.sum_card_fiberwise_eq_card_filter
      Finset.univ Finset.univ (restrict h)
  rw [Finset.sum_congr rfl (fun b _ => hc b), Finset.sum_const, Finset.card_univ,
      card_orbit, smul_eq_mul, mul_comm, ← rel_mul h] at hsum
  exact (hc a).trans (mul_right_cancel₀ idx_pos.ne' hsum)


include h in
lemma rad_rel : rad L e ^ rel L K e = rad K e := by
  apply (pow_left_inj₀ (pow_pos rad_pos _).le rad_pos.le (idx_pos (K := K) (e := e)).ne').mp
  rw [← pow_mul, rel_mul h, rad_pow, rad_pow]

open Module in
lemma rel_bound (e : Pad p) (hkl : K ≤ L)
    {n : ℕ} (hn : finrank ℚ L ≤ n * finrank ℚ K) :
    rel L K e ≤ n := by
  have t := Subgroup.relIndex_mul_index (fixer_le.mpr hkl)
  rw [index_fixer, index_fixer] at t
  change ((fixer L).comap (inertia e).subtype).relIndex _ ≤ _
  rw [Subgroup.relIndex_comap]
  exact (Subgroup.relIndex_le_of_le_right (Subgroup.map_comap_le _ (fixer K))
    (left_ne_zero_of_mul (t.trans_ne finrank_pos.ne'))).trans
    (Nat.le_of_mul_le_mul_right (t.trans_le hn) finrank_pos)

end OAI.NumberTheory.ShaFiniteness.Ram
