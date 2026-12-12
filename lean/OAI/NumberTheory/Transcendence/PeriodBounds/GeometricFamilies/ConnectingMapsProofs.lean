module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.ConnectingMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Transport
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Naturality
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.TransportProof
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FiniteMapsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity.Rules.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity.Rules :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity.of_prerequisites
    (@OAI.NumberTheory.Transcendence.ArtinKit.assembled)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.ArtinKit.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Harmony.holds)
