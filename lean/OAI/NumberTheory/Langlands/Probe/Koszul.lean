module

public import OAI.NumberTheory.Langlands.Probe.Line
public import OAI.NumberTheory.Langlands.Probe.Axis
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Coordinate Koszul cubes on the category of lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

variable {ι G : Type} [AddCommGroup G] [LinearOrder G]

namespace Koszul

variable (d : ι → ℕ) (x : ι → G) (i : ι) (h : G)

/-- Weight of selected coordinates. -/
def weight (s : Fin (d i + 1) → Bool) : Fin (d i + 1) → G :=
  fun j => if s j then h else 0

def level (s : Fin (d i + 1) → Bool) : ι → G :=
  x + axis i (∑ j, weight d i h s j)

variable [IsOrderedAddMonoid G]
variable {h}

def edge (hh : 0 ≤ h) {s t : Fin (d i + 1) → Bool} (le : s ≤ t) :
    Monom d (level d x i h s) (level d x i h t) :=
  .along d i (weight d i h t - weight d i h s) (by
    intro j
    change 0 ≤ weight d i h t j - weight d i h s j
    apply sub_nonneg.mpr
    have := le j
    unfold weight
    revert this
    cases s j <;> cases t j <;> simp [hh]) _ _ (by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, map_sub, level, add_sub_add_left_eq_sub])

@[simp]
theorem edge_pow_here (hh : 0 ≤ h) {s t : Fin (d i + 1) → Bool} (le : s ≤ t) :
    (edge d x i hh le).pow i = weight d i h t - weight d i h s := by simp [edge]

@[simp]
theorem edge_pow_away (hh : 0 ≤ h) {s t : Fin (d i + 1) → Bool}
    (le : s ≤ t) {k} (w : k ≠ i) : (edge d x i hh le).pow k = 0 := by simp [edge, w]

theorem edge_comp (hh : 0 ≤ h) {s t u : Fin (d i + 1) → Bool}
    (le : s ≤ t) (le' : t ≤ u) :
    (edge d x i hh le).comp (edge d x i hh le') = edge d x i hh (le.trans le') := by
  ext k j
  obtain rfl | w := eq_or_ne k i
  · simp only [Monom.comp_pow, Pi.add_apply, edge_pow_here, Pi.sub_apply]
    rw [add_comm, sub_add_sub_cancel]
  · simp [w]

end Koszul

open Koszul

/-- The `d i + 1` dimensional cube of coordinate shifts at axis `i`, step `h`. -/
@[simps]
def koszul [IsOrderedAddMonoid G] (d : ι → ℕ) (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) :
    (Fin (d i + 1) → Bool) ⥤ Line G d where
  obj s := bundle d (level d x i h s)
  map f := (edge d x i hh (fun j => (f j).le)).edge
  map_id s := by rw [← Monom.edge_id]; congr 1; exact Subsingleton.elim _ _
  map_comp f g := by rw [← Monom.edge_comp, edge_comp]

end OAI.NumberTheory.Langlands.Probe
