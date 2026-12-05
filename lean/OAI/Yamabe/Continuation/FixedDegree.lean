module

public import OAI.Yamabe.Continuation.Involution
public import OAI.Yamabe.Gauge.OperatorPair

namespace OAI

public section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe.Gauge

variable {G X Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A pair restricted to the subspaces fixed by configuration and equation
involutions. Does not change the gauge space. -/
@[expose] noncomputable def fixedPair (u : X →L[ℝ] X) (v : Y →L[ℝ] Y) (p : OperatorPair G X Y) :
    OperatorPair G (Fixed u) (Fixed v) where
  L := proj u ∘L p.L
  D := proj v ∘L p.D ∘L (Fixed u).subtypeL

end Yamabe.Continuation.PerturbedEquations

end

end OAI
