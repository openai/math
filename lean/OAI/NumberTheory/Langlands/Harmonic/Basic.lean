module

public import OAI.NumberTheory.Langlands.QuaternionicBasic
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.TimeGroup
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The common harmonic representation

Common input to Papers 2, 3 and later papers. Our action `ρ` is on the
**left**; normalized pullback on forms agrees with the inverse action. We work
with complex Hilbert space structure (hence operator I), with a second anticommuting
unit `quat.J`. Use `HilbRep` instead when the latter is not yet available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Left representation on degree one, with its quaternionic structure. -/
structure Harmonic (K : Type*) [Group K] [TopologicalSpace K] extends HilbRep (TimeGroup K) where
  unitary : toHilbRep.Unitary
  quat : QuatStr V
  commute (z) (x) : quat.J (ρ z x) = ρ z (quat.J x)

namespace Harmonic

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K)

instance : CoeSort (Harmonic K) Type := ⟨fun H => H.V⟩

/-- Pullback (before unitary normalization). -/
def pull (z : TimeGroup K) : H →L[ℂ] H := (Real.exp (z.1.toAdd / 2) : ℂ) • H.ρ z⁻¹

end Harmonic

end OAI.NumberTheory.Langlands
