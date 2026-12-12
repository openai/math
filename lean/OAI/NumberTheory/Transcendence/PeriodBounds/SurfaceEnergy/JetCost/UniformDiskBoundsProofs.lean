module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergyJets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformJets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.SecantBound
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.InterpolationLawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphTheoremsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegralProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.EnergyLawsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Sail.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Sail.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Sail.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasInterchange.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Streams.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Water.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Water.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Green.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.PureSpaceCriterion.holds.{«u»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Bloom.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Bloom :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Bloom.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Sail.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TranslatedPoints.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TranslatedPoints :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TranslatedPoints.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Sail.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Streams.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Water.holds.{(0+1)})
