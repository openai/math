module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StabilizationTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.HoleCosts

/-!
# Old rooms as Arenas (assembly premise)

Every ThermalInput has an Arena presentation via the specified old rooms.
Also provides TC instances for the room spaces, including W and purity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

instance [Digit] (F : ThermalInput) [F.Policy] : Mask.Full F.Bin :=
  ⟨F.lower, F.poly⟩

class OriginalSpaceLaws : Prop extends InterpolationSystem where
  [gauzy : NegligiblePermutation]
  [spring : SurfaceEnergy.Spring.{1,1}]
  [rise : SurfaceEnergy.SweepEstimates.{0,1}]
  registry [InterpolationSystem] [NegligiblePermutation] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] :
    Nonempty F.Registry

attribute [instance] OriginalSpaceLaws.gauzy OriginalSpaceLaws.spring OriginalSpaceLaws.rise

namespace ThermalInput

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

def R : F.Registry := Classical.choice (OriginalSpaceLaws.registry F)

abbrev A : Arena := F.R.A

instance : F.A.FlagInterpolation := F.R.flare
instance : F.A.Fold := F.R.fold

end ThermalInput

end OAI.NumberTheory.Transcendence.PeriodBounds
