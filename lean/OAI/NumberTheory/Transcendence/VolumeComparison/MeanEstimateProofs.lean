module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Archimedean
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.DeckInvarianceProofs

public section

theorem OAI.NumberTheory.Transcendence.VolumeComparison.MeanEstimate.holds :
    OAI.NumberTheory.Transcendence.VolumeComparison.MeanEstimate :=
  @OAI.NumberTheory.Transcendence.VolumeComparison.MeanEstimate.of_prerequisites
    (@OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Breeze.holds)
