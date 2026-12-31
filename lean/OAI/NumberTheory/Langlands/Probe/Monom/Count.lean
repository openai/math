module

public import OAI.NumberTheory.Langlands.Probe.Monom
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finsupp.Multiset

/-!
# Numbers of integral monomials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Monom

variable {ι : Type} {d : ι → ℕ} {x y : ι → ℤ}

private def equivNat (h : x ≤ y) :
    Monom d x y ≃
      ((i : ι) → {p : Fin (d i + 1) → ℕ // ∑ j, p j = (y i - x i).toNat}) where
  toFun m i := ⟨fun j => (m.pow i j).toNat, by
    rw [← Int.ofNat_inj, Nat.cast_sum, Int.toNat_of_nonneg (sub_nonneg.mpr (h i))]
    simp only [Int.toNat_of_nonneg (m.nonneg i _)]
    exact m.degree i⟩
  invFun p := ⟨fun i j => (p i).1 j, fun _ _ => Int.natCast_nonneg _, fun i => by
    rw [← Nat.cast_sum, (p i).2, Int.toNat_of_nonneg (sub_nonneg.mpr (h i))]⟩
  left_inv m := by ext i j; exact Int.toNat_of_nonneg (m.nonneg i j)
  right_inv p := by ext; exact Int.toNat_natCast _

private theorem equiv_sym (h : x ≤ y) :
    Nonempty (Monom d x y ≃ ((i : ι) → Sym (Fin (d i + 1)) (y i - x i).toNat)) :=
  ⟨(equivNat h).trans (Equiv.piCongrRight fun _ => (Sym.equivNatSumOfFintype ..).symm)⟩

theorem empty (h : ¬ x ≤ y) : IsEmpty (Monom d x y) :=
  ⟨fun m => h m.le⟩

instance [Finite ι] : Finite (Monom d x y) := by
  by_cases h : x ≤ y
  · exact Finite.of_equiv _ (equiv_sym h).some.symm
  · have := empty (d := d) h
    infer_instance

theorem card [Fintype ι] (h : x ≤ y) :
    Nat.card (Monom d x y) = ∏ i, Nat.choose ((y i - x i).toNat + d i) (d i) := by
  rw [Nat.card_congr (equiv_sym h).some, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Sym.natCard_sym_eq_choose, Nat.card_fin]
  generalize (y i - x i).toNat = n
  rw [show d i + 1 + n - 1 = n + d i by omega, ← Nat.choose_symm (by omega : n ≤ n + d i)]
  congr 1; omega

end OAI.NumberTheory.Langlands.Probe.Monom
