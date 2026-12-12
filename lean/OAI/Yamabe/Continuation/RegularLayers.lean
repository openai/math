module

public import OAI.Yamabe.Continuation.LayerCompactification
public import OAI.Yamabe.Continuation.ScalarSpan
public import OAI.Yamabe.Degree.GaugeDegree

/-!
Regularity hypotheses and the monopole count on each layer at a given parameter.
-/

namespace OAI

@[expose] public section
noncomputable section

open scoped ContDiff

namespace Yamabe.Continuation.EquationLayer
open Degree StratumInduction.Lifting

variable {I : Type} (l : EquationLayer I)

/-- Analytic assumptions on one layer.

* Each unperturbed problem is a global Fredholm problem modulo gauge,
  with formal dimension d; orientable at time zero if d+1 ≥ 0.
* Problems and forces smooth and equivariant; forces have compact derivative.
* Free action on invariant open U.
* Enough forces: a split spanning property at each configuration in U.
  Allow multipliers from a Banach space in which multipliers taking
  forces to forces (on U) are dense.
-/
structure RegularEquation : Prop where
  fredholmEquation : ∀ t, Degree.FredholmEquation l.a l.b (l.f t) l.d
  orient : 0 ≤ l.index → Degree.Orientable l.a l.b (l.f 0)
  smooth : ContDiff ℝ ∞ (Function.uncurry l.f)
  probe_smooth : ∀ i, ContDiff ℝ ∞ (Function.uncurry (l.probe i))
  probe_equivariant : ∀ i t, Degree.Equivariant l.a l.b (l.probe i t)
  probe_compact : ∀ i t x, IsCompactOperator (fderiv ℝ (l.probe i t) x)
  openU : IsOpen l.U
  stable : l.a.Stable l.U
  free : ∀ x ∈ l.U, l.a.Free x
  span : HasScalarSpan l.U l.probe

/-- For a good layer with d=0, if the unperturbed problem at time t has
solution set in U compact modulo gauge, this is the absolute count
according to the Fredholm degree. -/
def count (t : ℝ) : ℕ := Degree.absoluteDegree l.a l.b (l.f t) (l.roots t)

end Yamabe.Continuation.EquationLayer

end

end

end OAI
