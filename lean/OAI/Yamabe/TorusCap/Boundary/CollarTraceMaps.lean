module

public import OAI.Yamabe.TorusCap.Boundary.CollarTrace
public import OAI.Yamabe.TorusCap.Bochner.Definitions
public import OAI.Yamabe.Gauge.SobolevOperator
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.TorusCap.Boundary.CollarPacked

namespace OAI

set_option autoImplicit false
public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Yamabe.Manifolds Yamabe.Monopole

open Gauge Sobolev OAI.Yamabe.Boundary

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
variable {m : ℕ} [HighOrder m] {i : ℕ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem CollarCompatible.variationTrace_pack (h : CollarCompatible t B q)
    (x : ConfigurationSpace B.bundle m) :
    variationTrace t B m x =
      Modes.map BoundaryFiber.tanL
        (Bochner.configurationTrace m
          ((B.push fullSymbol.ρ).boundaryTrace t m (sobolevDomainIdentification B.bundle q.solderForm m x))) := by
  rw [variationTrace_apply, variationJets_eq h level_pos]; rfl

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
