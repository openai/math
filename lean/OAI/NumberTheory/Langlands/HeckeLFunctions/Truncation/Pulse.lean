module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Loss object through an arithmetic passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}

structure Pulse (p : Passage U R S) where
  X : ∀ i, (R i).Bundle
  Y : ∀ i, (R i).Bundle
  A : S.Bundle
  B : S.Bundle
  x : Bridge p X A
  y : Bridge p Y B
  f : ∀ i, Mor (X i).gen (Y i).gen
  g : Mor A.gen B.gen

namespace Pulse

variable (P : Pulse p)

abbrev dom (i) := (P.X i).domain (P.Y i) (P.f i)

abbrev loss (i) := (P.dom i).quot

abbrev dom' := P.A.domain P.B P.g

abbrev loss' := P.dom'.quot

structure Bounded : Prop where
  neutral (i) : (P.X i).Neutral
  away : ∃ c : ℝ, ∀ i, c ≤ ((P.X i).bip (P.Y i)).d (P.f i).graph
  graph : P.x.GenMor P.y P.f P.g

end Pulse

end OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation
