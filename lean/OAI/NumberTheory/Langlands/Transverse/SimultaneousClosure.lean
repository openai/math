module

public import OAI.NumberTheory.Langlands.Transverse.Simultaneous
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.Transverse.Strong.SimultaneousProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Closure: simultaneous projection -/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open MeasureTheory

/-- Simultaneous projection in arithmetic (works in arbitrary extension wire systems;
no separate claim here about window profiles). -/
theorem base_simultaneous (B : Base) [B.Valid] [B.R.NeutralTensor]
    {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (X : B.R.N) :
    Nonempty (Simultaneous μ X) := by
  exact (BaseStrongAPI.proved.strong B).simultaneous_label (BaseTailsAPI.proved.tails B) μ X

end OAI.NumberTheory.Langlands.Transverse
