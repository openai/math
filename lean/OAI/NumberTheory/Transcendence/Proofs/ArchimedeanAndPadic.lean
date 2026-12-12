module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.NoisySpec
public import OAI.NumberTheory.Transcendence.Tensor.Robust.TwirlSpec
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Tensor.Dual.Noisy
import OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice

/-! # Archimedean And Padic -/

public section

theorem OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.NoisyProbe.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.NoisyProbe :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.NoisyProbe.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice.assembled)
