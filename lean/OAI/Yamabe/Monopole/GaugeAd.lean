module

public import OAI.Yamabe.Monopole.GaugeLie
public import OAI.Yamabe.Manifolds.Lie.Adjoint

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

open Manifolds

/-- The smooth adjoint action on the gauge Lie algebra. -/
abbrev CoveringGaugeGroup.ad : CoveringGaugeGroup →G (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) :=
    Lie.Ad CoveringGaugeGroup

/-- Lie bracket on the gauge algebra. -/
abbrev GaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra :=
    Lie.ad CoveringGaugeGroup

end Yamabe.Monopole

end

end

end OAI
