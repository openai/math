module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal
public import OAI.NumberTheory.Langlands.ResolutionArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph

/-!
# Wires at a horizontal level

The wire category is always `B.R.NG`, with **all ambient generic
arrows**. On these wires we also use horizontal bundles, cuts and
generic arrows, viewed inside the ambient ones by realization. Tensor
and biproduct on horizontal bundles need not commute with this
association definitionally; the usual comparison isomorphisms apply.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level)

/-- Horizontal bundle of a wire. -/
abbrev wire (X : B.R.NG) : L.H.Bundle :=
  (L.horiz false).F.bundle X

variable {X Y : B.R.NG}

/-- Horizontal generic arrow displayed as ambient generic arrow. -/
@[implicit_reducible]
def liftArrow : Mor (L.wire X).gen (L.wire Y).gen → Mor X Y :=
  (L.horiz false).realize.arrow

/-- Horizontal cut displayed as ambient cut. -/
@[implicit_reducible]
def liftCut : (L.wire X).Cut → (B.R.ofNG X).Cut :=
  (L.horiz false).realize.cut

/-- Rationality of a wire arrow at this level. -/
def WireRat (f : Mor X Y) : Prop :=
  ∃ g, (L.wire X).Rat (L.wire Y) g ∧ L.liftArrow g = f


/-- Choose a horizontal representative if one exists, else zero. -/
def downArrow (f : Mor X Y) : Mor (L.wire X).gen (L.wire Y).gen :=
  open Classical in if h : ∃ g, L.liftArrow g = f then h.choose else 0
