module
public import OAI.Yamabe.TorusCap.FullTrace.Identities
public import OAI.Yamabe.TorusCap.TraceDecomposition
public import OAI.Yamabe.TorusCap.FourierGradient

namespace OAI

/-!
Lifts from the tangential trace to the full incoming trace, and the soft
transverse connection projection for cap-boundary duality.
-/

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole

namespace FullTrace

def liftPlus (t : TorusAngles) : TangentialTrace →L[ℝ] FullTrace :=
  plus t ∘L ofTan ∘L (1 + 1 - TangentialTrace.projection t .positive)

def liftMinus (t : TorusAngles) : TangentialTrace →L[ℝ] FullTrace :=
  minus t ∘L ofTan ∘L (1 + 1 - TangentialTrace.projection t .negative)

/-- Soft transverse connection projection in the full trace. -/
def lowModeZ (t : TorusAngles) : FullTrace →L[ℝ] FullTrace :=
  ofTan ∘L TangentialTrace.ofZ t ∘L TangentialTrace.transverseProjection t ∘L tan

end FullTrace
end Yamabe.TorusCap

end

end OAI
