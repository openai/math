module

public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
public import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.Computability

/-!
# Theorem C: the smallest four-term exception

See `Four.ExceptionalLocus` for definitions and individual clauses and
`Four.Algorithm.Computability` for the computability clause. Lines
223–239 in Main.
-/

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

/-- Theorem C: the smallest exceptional locus, computable at rational c.
Computability concerns the equations of the exceptional curves and their union. -/
@[expose] public def MinimalFourTermException : Prop :=
  (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad

end OAI.NumberTheory.Vojta.Unbounded
