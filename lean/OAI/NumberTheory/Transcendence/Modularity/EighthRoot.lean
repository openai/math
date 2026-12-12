module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import OAI.NumberTheory.Transcendence.Modularity.Base
import OAI.NumberTheory.Transcendence.Modularity.Galois.UnitParam

/-!
# Elementary facts on roots of unity
-/

public section

namespace OAI.NumberTheory.Transcendence.Modularity

lemma eighth_fourth_pow {R : Type*} [CommRing R] [NoZeroDivisors R]
    {x : R} (hx : IsPrimitiveRoot x 8) : x^4 = -1 :=
  IsPrimitiveRoot.eq_neg_one_of_two_right (hx.pow (by decide) rfl)

lemma eighth_add_inv_sq {K : Type*} [Field K] {x : K} (hx : IsPrimitiveRoot x 8) :
    (x + x⁻¹)^2 = 2 := by
  have := hx.ne_zero (by decide)
  field_simp
  linear_combination eighth_fourth_pow hx

open UnitParam in
lemma exists_primitive_padic (q : Nat.Primes) {n : ℕ} (h : n ∣ q.val-1) :
    ∃ x : ℚ_[q], IsPrimitiveRoot x n := by
  let N := Nat.card (Torsion q)
  obtain ⟨k,hk⟩ : n ∣ N := h.trans (by
    unfold N
    rw [card_torsion]; split
    · next he => rw [he]; decide
    · exact dvd_rfl)
  have hg : IsPrimitiveRoot (generator q) N :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_card_of_forall_mem_zpowers (generator_spec q))
  have hx := hg.pow Nat.card_pos (hk.trans (mul_comm ..))
  have hi : Function.Injective (MonoidHom.inl (Torsion q) (Multiplicative ℤ_[q])) :=
    fun _ _ e => congrArg Prod.fst e
  exact ⟨_,(((hx.map_of_injective hi).map_of_injective (equiv q).symm.injective).map_of_injective
    (unitIn_injective q)).map_of_injective (f := Units.coeHom _) Units.val_injective⟩

end OAI.NumberTheory.Transcendence.Modularity
