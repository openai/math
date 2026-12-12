module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Pivoting scalar minor

Towards *Arithmetic estimates* §§H9,13, and *p-adic Schanuel* Theorem 8.1.

An equation pattern for a positive primitive presentation.
Stage here: just integer scalars, before replacing each entry by
a multiple of identity. One column per unknown. Kept in reduced
form: a choice of **identity** columns on the equations,
the output cleared there. Also one more column, the anchor, at which
the output is 1. Thus the whole scalar minor with the output
is upper triangular with unit diagonal. Indeed the only clearing
needed on the stack is subtracting multiples of that last row;
also works in a variant with projections on other columns in
the output.

Here each step (sum, intersection) is explicit; no height cost
to remember for rationals, even entries bounded by 1
(including after clearing). Interpretation later, including
putting back the column scalings and gates.

Credits OAI.NumberTheory.Transcendence papers and related works in the project on
compiling into rows, in particular
`OAI.NumberTheory.Transcendence.Schanuel.ModeTests`, `OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

structure ScalarPivot where
  /-- Rows (excluding the output). -/
  Q : Type
  [fq : Fintype Q]
  [dq : DecidableEq Q]
  /-- Columns. -/
  C : Type
  [fc : Fintype C]
  [dc : DecidableEq C]
  eqn : Q → C → ℤ
  out : C → ℤ
  pivot : Q → C
  anchor : C

namespace ScalarPivot

attribute [instance] fq dq fc dc

variable (x y : ScalarPivot)

instance : Nonempty x.C := ⟨x.anchor⟩

structure Valid : Prop where
  eqn_pivot (q r) : x.eqn q (x.pivot r) = if q = r then 1 else 0
  out_pivot (q) : x.out (x.pivot q) = 0
  out_anchor : x.out x.anchor = 1
  abs_eqn (q c) : |x.eqn q c| ≤ 1
  abs_out (c) : |x.out c| ≤ 1
  abs_clear (q c) : |x.eqn q c - x.eqn q x.anchor * x.out c| ≤ 1

/-- Pivot for all rows. -/
def allPivot : Option x.Q → x.C := fun q => q.elim x.anchor x.pivot

@[simp] lemma allPivot_none : x.allPivot none = x.anchor := rfl

@[simp] lemma allPivot_some (q) : x.allPivot (some q) = x.pivot q := rfl

namespace Valid

variable {x} (v : x.Valid)
include v

lemma pivot_injective : Function.Injective x.pivot := by
  intro q r h
  have := congrArg (x.eqn q) h
  rw [v.eqn_pivot, ite_eq_left rfl, v.eqn_pivot] at this
  split at this
  · assumption
  · simp at this

lemma pivot_ne_anchor (q) : x.pivot q ≠ x.anchor := by
  intro h
  have := congrArg x.out h
  simp [v.out_pivot, v.out_anchor] at this

lemma allPivot_injective : Function.Injective x.allPivot := by
  rintro (_|q) (_|r) h
  · rfl
  · exact (v.pivot_ne_anchor r h.symm).elim
  · exact (v.pivot_ne_anchor q h).elim
  · exact congrArg some (v.pivot_injective h)

lemma rows_le : Fintype.card x.Q + 1 ≤ Fintype.card x.C := by
  simpa using Fintype.card_le_of_injective _ v.allPivot_injective

end Valid

/-- One variable, no equation. -/
@[implicit_reducible] def single : ScalarPivot where
  Q := Empty
  C := Unit
  eqn := Empty.elim
  out _ := 1
  pivot := Empty.elim
  anchor := ()

/-- Juxtapose, with sum of outputs. Pivot for output comes from the right. -/
@[implicit_reducible] def join : ScalarPivot where
  Q := x.Q ⊕ y.Q
  C := x.C ⊕ y.C
  eqn := Sum.elim
    (fun q => Sum.elim (x.eqn q) (fun _ => 0))
    (fun q => Sum.elim (fun _ => 0) (y.eqn q))
  out := Sum.elim x.out y.out
  pivot := Sum.map x.pivot y.pivot
  anchor := .inr y.anchor

/-- Juxtapose, with an extra equation (outputs equal). Use the left
anchor as pivot for this equation; output is the right-hand output.
In the left-hand equations clear the left anchor column using that
extra equation, i.e. subtract that equation times the coefficient
at this anchor. -/
@[implicit_reducible] def meet : ScalarPivot where
  Q := Option (x.Q ⊕ y.Q)
  C := x.C ⊕ y.C
  eqn q := q.elim (Sum.elim x.out (fun c => -y.out c)) (Sum.elim
    (fun i => Sum.elim
      (fun c => x.eqn i c - x.eqn i x.anchor * x.out c)
      (fun c => x.eqn i x.anchor * y.out c))
    (fun i => Sum.elim (fun _ => 0) (y.eqn i)))
  out := Sum.elim (fun _ => 0) y.out
  pivot q := q.elim (.inl x.anchor) (Sum.map x.pivot y.pivot)
  anchor := .inr y.anchor

/-- May postcompose the contribution of a `loose` column to the output
by any matrix (keeping simple block formulas even after clearing). -/
def Loose (c : x.C) : Prop :=
  c ≠ x.anchor ∧ ∀ q, x.eqn q x.anchor = 0 ∨ x.eqn q c = 0

end ScalarPivot

end OAI.NumberTheory.Transcendence.VolumeComparison
