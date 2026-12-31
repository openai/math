module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactSamples
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-!
# Input slot meter from score samples

Conversion API. Signed Gaussian score families realize a meter of
their joint values. Pairing assumptions yield the mixed moment exactly;
the weaker mixed normal-combination certificate suffices to control
empirical variance (via sums at common sample index).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

def TrialsResult : Prop :=
  ∀ {R : Arith} [Arith.Coherent R] [Arith.Complete R] {P : PrimePlaces R}
    {s : Signal}, P.ValidOn s.good → s.Valid → HasSamples P s → HasInput P s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
