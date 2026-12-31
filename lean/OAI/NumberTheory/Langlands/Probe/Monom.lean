module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Monomials between line exponents (P4 projective probes)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

variable {ι G : Type} [AddCommGroup G] [LinearOrder G]

/-- A coordinate monomial from `x` to `y`. Powers live in the exponent group
(`ℚ` for infinite probes and `ℤ` for finite-mesh probes). -/
@[ext]
structure Monom (d : ι → ℕ) (x y : ι → G) where
  pow : (i : ι) → Fin (d i + 1) → G
  nonneg : 0 ≤ pow
  degree : ∀ i, ∑ j, pow i j = y i - x i

namespace Monom

variable {d : ι → ℕ} {w x y z : ι → G}

@[simps]
def id (d : ι → ℕ) (x : ι → G) : Monom d x x where
  pow := 0
  nonneg := le_rfl
  degree i := by simp

variable [IsOrderedAddMonoid G]

@[simps]
def comp (m : Monom d x y) (n : Monom d y z) : Monom d x z where
  pow := m.pow + n.pow
  nonneg i j := add_nonneg (m.nonneg i j) (n.nonneg i j)
  degree i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, degree]
    rw [add_comm, sub_add_sub_cancel]

@[simp]
theorem id_comp (m : Monom d x y) : (id d x).comp m = m := by ext; simp

@[simp]
theorem comp_id (m : Monom d x y) : m.comp (id d y) = m := by ext; simp

theorem assoc (l : Monom d w x) (m : Monom d x y) (n : Monom d y z) :
    (l.comp m).comp n = l.comp (m.comp n) := by ext; simp [add_assoc]

theorem le (m : Monom d x y) : x ≤ y := fun i =>
  sub_nonneg.mp <| by
    rw [← m.degree]
    exact Finset.sum_nonneg fun j _ => m.nonneg i j

theorem pow_le (m : Monom d x y) (i) (j) : m.pow i j ≤ y i - x i := by
  rw [← m.degree]
  exact Finset.single_le_sum (f := m.pow i) (fun k _ => m.nonneg i k) (Finset.mem_univ j)

theorem pow_eq_zero (m : Monom d x y) {i} (h : x i = y i) (j) : m.pow i j = 0 :=
  le_antisymm ((m.pow_le i j).trans (by simp [h])) (m.nonneg i j)

instance : Unique (Monom d x x) where
  default := id d x
  uniq m := by
    ext i j
    exact m.pow_eq_zero rfl j

end Monom
end OAI.NumberTheory.Langlands.Probe
