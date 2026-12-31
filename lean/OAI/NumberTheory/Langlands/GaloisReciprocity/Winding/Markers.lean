module

public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.EN.Piece
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Standard Gaussian markers

Just data for stating the winding conclusions. In the application these
will be defined from a Gaussian lift at physical rate one, evaluated at time
one (metric factor one). The marker for a reading into a nontrivial finite
alphabet corresponds to the associated entropy ray at distance one: hence
the standard normal convention.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections EN

/-- Arithmetic passive registers indexed by finite alphabets, and
markers. In applications unit rank, marker law N(0,1) for nontrivial
target alphabet. -/
structure Markers (R : Arith) [R.Coherent] where
  bundle (A : Lab finiteKit) : R.Bundle
  mark {A B : Lab finiteKit} : Piece A B → Score2 (bundle A).Cut

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
