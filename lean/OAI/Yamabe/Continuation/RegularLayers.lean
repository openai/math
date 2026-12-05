module

public import OAI.Yamabe.Continuation.LayerCompactification
public import OAI.Yamabe.Continuation.ScalarSpan
public import OAI.Yamabe.Degree.GaugeDegree

namespace OAI

@[expose] public section
noncomputable section

open scoped ContDiff

namespace Yamabe.Continuation.EquationLayer
open Degree StratumInduction.Lifting

variable {I : Type} (l : EquationLayer I)

/-- Analytic assumptions on one layer.

* Each unperturbed problem is sound as a Fredholm problem modulo gauge,
  with formal dimension d; orientable at time zero if d+1 ≥ 0.
* Problems and probes smooth and equivariant; probes have compact derivative.
* Free action on invariant open U.
* Enough probes: they span the target pointwise on U, allowing
  scalar multiplier fields from a Banach space in which smooth
  multipliers (or others taking probes to probes) are dense.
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

/-- When d=0 and the unperturbed time-zero problem has
solutions in U compact modulo gauge, this is the absolute count
according to the Fredholm degree. -/
def count : ℕ := Degree.absoluteDegree l.a l.b (l.f 0) (l.roots 0)

end Yamabe.Continuation.EquationLayer

end

end

end OAI
