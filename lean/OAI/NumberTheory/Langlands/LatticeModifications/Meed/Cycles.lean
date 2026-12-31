module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Exponent
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-! # Cycle annihilator -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open Finset

def denom (q n : ℕ) :=
  Nat.lcm (∑ i ∈ range n, q^i) ((Ico 1 n).lcm (fun a => q^a - 1))

variable {q n : ℕ}

lemma exponent_eq (hq : 1 < q) : exponent q n = (q-1)*denom q n := by
  unfold exponent denom
  rw [← geom_sum_mul_of_one_le hq.le, mul_comm _ (q-1), Nat.lcm_mul_left]

lemma denom_pos (hq : 1 < q) (hn : 0 < n) : 0 < denom q n := by
  apply Nat.pos_of_ne_zero
  apply Nat.lcm_ne_zero
  · exact (sum_pos (fun _ _ => pow_pos (by omega) _) ⟨0, mem_range.mpr hn⟩).ne'
  · apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact (Nat.sub_pos_of_lt (one_lt_pow₀ hq (Nat.ne_zero_of_lt (mem_Ico.mp hi).1))).ne'

open Function

lemma extinguish {I : Type} {A : Type*} [Fintype I] [AddCommGroup A] (hq : 1 < q)
    (h : Fintype.card I ≤ n) (π : I ≃ I) (y : I → A)
    (hy : ∀ i, q • y i = y (π i)) (zero : ∑ i, y i = 0) (i) :
    denom q n • y i = 0 := by
  have shift (a : ℕ) : q^a • y i = y (π^[a] i) := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', mul_smul, ih, iterate_succ_apply', hy]
  have done {c} (dvd : c ∣ denom q n) (e : c • y i = 0) : denom q n • y i = 0 := by
    obtain ⟨k, hk⟩ := dvd
    rw [hk, mul_comm, mul_smul, e, smul_zero]
  let a := minimalPeriod π i
  have ap : 0 < a := minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i)
  have le : a ≤ Fintype.card I := minimalPeriod_le_card
  rcases (le.trans h).lt_or_eq with lt | rfl
  · have hd : q^a - 1 ∣ (Ico 1 n).lcm (fun j => q^j - 1) :=
      dvd_lcm (mem_Ico.mpr ⟨ap, lt⟩)
    apply done (hd.trans (Nat.dvd_lcm_right _ _))
    have eq : π^[a] i = i := isPeriodicPt_minimalPeriod ..
    rw [sub_nsmul _ (one_le_pow₀ hq.le), shift, eq, one_smul, add_neg_cancel]
  · let f : Fin a → I := fun j => π^[j.val] i
    have bij : Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun x z e => Fin.ext (iterate_injOn_Iio_minimalPeriod x.isLt z.isLt e),
        by simpa using le.antisymm h⟩
    apply done (Nat.dvd_lcm_left _ _)
    rw [sum_smul, ← Fin.sum_univ_eq_sum_range]
    simp_rw [shift]
    exact ((Equiv.ofBijective f bij).sum_comp y).trans zero

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
