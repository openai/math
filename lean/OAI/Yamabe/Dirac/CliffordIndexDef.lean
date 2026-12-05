module

public import OAI.Yamabe.Dirac.Operator
public import OAI.Yamabe.Index.SymbolData
public import OAI.Yamabe.Index.EllipticSymbol
public import OAI.Yamabe.Manifolds.MeasuredManifold

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Dirac.CliffordPair

open Manifolds Monopole Index

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

/-- Index of the Dirac symbol associated to the representation,
bundle and solder. -/
def index (r : SymbolData E F) (B : Bundle X SpinGaugeGroup) (θ : Solder X (Rn 4)) : ℤ :=
  symbolIndex (B.push r.ρ) (B.push r.τ) (r.principalSymbol θ)

end Yamabe.Dirac.CliffordPair

end

end OAI
