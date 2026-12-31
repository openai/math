module

public import OAI.NumberTheory.Langlands.RankHom
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Lattice

/-!
# Rank motion: test statistic

Common API for motions in the optimization-by-flags parts of P7, notably recurrence and
smooth sums. We compare the values
of *all* rank tests as a hidden parameter performs independent small random walks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

/-- Rank volume (don't require normalization of the least rank). -/
def vol (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] : ℝ := gap (⊤ : L) ⊥

/-- A family of equivariant rank tests.

* `L`: base lattice. The application is subobjects of the common object in
  a Frobenius comparison.
* `I`: indices for the blocks (vertices on "active" sides of the graph).
* `G`: parameter group (e.g. shears of the word registers).
* `K`: test lattice. Could be subobjects on a finite sum of amplified copies
  equipped with the page readings.
* `amb`: ambient amplification — controls decomposition into almost direct sums.
* `row i g`: row generator adding observations at vertex `i` with parameter `g`.
  Must lie inside `amb`, preserve joins and satisfy a rank-increment bound.
* `cost` bounds the scale of the amplification and the row rank cost.
* `equivariant`: simultaneous shifts of the parameters can be implemented by
  a common symmetry preserving rank and the ambient map.
-/
structure Test (L I G K : Type*)
    [Lattice L] [BoundedOrder L] [Ranked L] [Add G]
    [Lattice K] [BoundedOrder K] [Ranked K] where
  amb : RankHom L K
  cost : ℝ
  le_cost : amb.scale ≤ cost
  row : I → G → L → K
  subordinate : ∀ i g x, row i g x ≤ amb x
  sup : ∀ i g x y, row i g (x ⊔ y) = row i g x ⊔ row i g y
  lip : ∀ i g x y, gap (row i g x) (row i g y) ≤ cost * gap x y
  equivariant : ∀ h : G, ∃ e : K ≃o K, (∀ x, rk (e x) = rk x) ∧
    (∀ x, e (amb x) = amb x) ∧ (∀ i g x, e (row i g x) = row i (g + h) x)

variable {L I G K : Type*}
    [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
    [Lattice K] [BoundedOrder K] [Ranked K]

/-- Test value on a system of blocks and parameters. -/
def Test.eval (t : Test L I G K) (v : I → L) (s : I → G) : ℝ :=
  rk (Finset.univ.sup fun i => t.row i (s i) (v i))

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
