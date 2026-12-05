module

public import OAI.Yamabe.Surgery.CoframeLine
public import OAI.Yamabe.Surgery.CalibrationData

namespace OAI

/-! # Pairing of two rank-one recipes -/

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.SurfaceCalibration

open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Torsion formula for a pair. -/
def fuse (e f : Alternating E ℂ 1) (n m : Alternating E ℂ 2) : Alternating E ℂ 3 :=
  n ⋏ᵢ f - e ⋏ᵢ m

/-- Pair of two Lines. Taking the phase-saturation makes this
symmetric even when the inputs are not represented. -/
def pair (a b : SurfaceCalibration E) : SignedCalibration E :=
  ⟨a.metric + b.metric, a.weight * b.weight, a.logDerivative + b.logDerivative, a.area + b.area,
    {p | ∃ u ∈ a.phaseClass, ∃ v ∈ b.phaseClass,
      p ∈ phaseOrbit (u.1 ⋏ᵢ v.1) (fuse u.1 v.1 u.2 v.2)}⟩

def prod (a : SurfaceCalibration E) (b : SurfaceCalibration F) : SignedCalibration (E × F) :=
  pair (a.pull (ContinuousLinearMap.fst ℝ E F))
       (b.pull (ContinuousLinearMap.snd ℝ E F))

end Yamabe.Surgery.SurfaceCalibration

end

end

end OAI
