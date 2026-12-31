module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Length
import OAI.NumberTheory.Langlands.AcReassociation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Column comparison on a grid

An input k has one source Xₖ; all inputs have a common target Y.
Each arrow is given diagonally in blocks i. Compare sum costs on
matrices between grids when entries commute. Key hypothesis: low
loss on each stripe, i.e. on the row at a fixed i.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

structure Grid (B : Bench) (κ ι : Type) [Fintype ι] where
  X : κ → B.N
  Y : B.N
  A : κ → ι → B.N
  C : ι → B.N
  x : ∀ k, Slots (A k) (X k)
  y : Slots C Y
  path : ∀ k i, B.Arr (A k i) (C i)

namespace Grid

variable {B : Bench} {κ ι : Type} [Fintype κ] [Fintype ι]
  (P : Grid B κ ι)

def vert : B.Arr (bipro P.X) P.Y :=
  (Slots.std P.X).row fun k => (P.x k).diag P.y (P.path k)

theorem incl_vert (k : κ) :
    (Slots.std P.X).incl k ≫ₐ P.vert = (P.x k).diag P.y (P.path k) :=
  Slots.incl_row ..

/-- Row presentation at i (allowing changes of basis). -/
structure Stripe (i : ι) where
  U : B.N
  V : κ → B.N
  cut : Slots V U
  leg : ∀ k, B.Arr (V k) (P.A k i)
  test : B.Arr U (P.C i)
  part : ∀ k, cut.incl k ≫ₐ test = leg k ≫ₐ P.path k i
  rank : ∀ k, B.rank (V k) = B.rank (P.A k i)

variable {H : Heart} (e : B.Eye H)

def Handles (fee : ι → ℝ) :=
  ∀ i, ∃ s : P.Stripe i, B.rank s.U - e.cost s.test ≤ fee i

theorem loss {fee : ι → ℝ} (h : P.Handles e fee) :
    B.rank (bipro P.X) - e.cost P.vert ≤ ∑ i, fee i := by
  choose s hs using h
  have cost : ∑ i, e.cost (s i).test ≤ e.cost P.vert := by
    apply reaches e P.y
    intro i
    refine ⟨(s i).cut.row (fun k =>
      (s i).leg k ≫ₐ (P.x k).incl i ≫ₐ (Slots.std P.X).incl k), ?_⟩
    apply (s i).cut.out
    intro k
    rw [raₐ% (s i).cut.incl_row, Mor.seq_assoc, Mor.seq_assoc, P.incl_vert,
      (P.x k).incl_diag, raₐ% (s i).part]
  have rank : B.rank (bipro P.X) = ∑ i, B.rank (s i).U := by
    simp only [rankBipro e P.X, fun k => rankSlots e (P.x k),
      fun i => rankSlots e (s i).cut, Stripe.rank]
    exact Finset.sum_comm
  refine (sub_le_sub (le_of_eq rank) cost).trans ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => hs i

theorem compare {ι' : Type} [Fintype ι'] (Q : Grid B κ ι')
    (f : ∀ k, B.Arr (P.X k) (Q.X k)) (g : B.Arr P.Y Q.Y)
    {a : ι → ℝ} {b : ι' → ℝ}
    (pa : P.Handles e a) (qb : Q.Handles e b)
    (sq : ∀ k i j,
      (P.x k).entry (Q.x k) (f k) i j ≫ₐ Q.path k j =
      P.path k i ≫ₐ P.y.entry Q.y g i j) :
    Tracks (∑ k, e.cost (f k)) (e.cost g)
      (∑ k, B.rank (P.X k)) (B.rank P.Y)
      (∑ i, a i) (∑ j, b j) := by
  rw [← rankBipro e P.X, ← cost_diag e (Slots.std P.X) (Slots.std Q.X)]
  refine follows e _ _ P.vert Q.vert ?_ (P.loss e pa) (Q.loss e qb)
  apply (Slots.std P.X).out
  intro k
  rw [raₐ% (Slots.std P.X).incl_diag, Q.incl_vert, raₐ% P.incl_vert]
  exact Slots.square _ _ _ _ _ _ _ _ (sq k)

end Grid
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
