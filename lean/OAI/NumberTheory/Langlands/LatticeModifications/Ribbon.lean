module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bind
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OAI.NumberTheory.Langlands.Spigot

/-!
# Tensor-book ribbon fuel calculations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.tensorBook

open scoped Ac


variable {K : Ac.{0}} [Tensor K] {r : K → ℝ} {α : Type} [DecidableEq α]
  (X : α → K)

def openOne {w : Finset α} {i : α} (h : i ∈ w) :
    IsoA (X i ⊗ₒ (tensorBook X).v (w \ {i})) ((tensorBook X).v w) :=
  ((tensorBook.one X i).tensor (.refl _)).trans <|
    ((tensorBook.strong _ w).mul_iso
      ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr h)⟩ (by simp)).iso

theorem ribbon_rank (hr : Spigot.IsRank r) (hu : r (tUnit K) = 1) (w : Finset α) :
    r ((tensorBook X).v w) = ∏ i ∈ w, r (X i) := by
  induction w using Finset.induction with
  | empty =>
    rw [← hr.iso (tensorBook.strong X ∅).unit_iso.iso, hu, Finset.prod_empty]
  | @insert i w hi ih =>
    have e := openOne X (Finset.mem_insert_self i w)
    rw [← hr.iso e, hr.tensor, Finset.prod_insert hi]
    rw [show insert i w \ {i} = w by ext j; by_cases h : j = i <;> simp [h, hi], ih]

end OAI.NumberTheory.Langlands.LatticeModifications.tensorBook
