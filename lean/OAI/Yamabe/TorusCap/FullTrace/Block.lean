module
public import OAI.Yamabe.TorusCap.FullTrace.Identities
public import OAI.Yamabe.Boundary.PoissonRate
import OAI.Yamabe.TorusCap.SpectralDecomposition

namespace OAI

/-!
# Boundary spectral projections and normalized principal symbol
-/

namespace Yamabe.TorusCap
public noncomputable section

open Yamabe Monopole Manifolds Gauge Boundary
open scoped RealInnerProductSpace

open scoped Topology ContDiff

namespace FullTrace

lemma isCompact_bhat_plus (t : TorusAngles) :
    IsCompactOperator ((1 - bhat BoundaryFiber.sym (gaugeOrder+1) : FullTrace →L[ℝ] FullTrace) ∘L plus t) :=
  (SpectralAnalysis.isCompact_bhat_plus t)

lemma isCompact_bhat_minus (t : TorusAngles) :
    IsCompactOperator ((1 + bhat BoundaryFiber.sym (gaugeOrder+1) : FullTrace →L[ℝ] FullTrace) ∘L minus t) :=
  (SpectralAnalysis.isCompact_bhat_minus t)

end FullTrace

end
end Yamabe.TorusCap

end OAI
