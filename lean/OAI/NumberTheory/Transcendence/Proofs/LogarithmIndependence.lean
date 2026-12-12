module

public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann
public import OAI.NumberTheory.Transcendence.Exponential.ME.Source
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import OAI.NumberTheory.Transcendence.Curves.Shrink
import OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity

/-! # Logarithm Independence -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCurve :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled)
