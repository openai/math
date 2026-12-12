module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Engine
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
import OAI.NumberTheory.Transcendence.MixedTate.Actor.Proof
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Independence
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Scales
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Transfer
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials

/-! # Hoffman Basis -/

public section

theorem OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales :=
  @OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.LoopD.DRigid.assembled :
    OAI.NumberTheory.Transcendence.LoopD.DRigid :=
  @OAI.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.DQual.assembled :
    OAI.NumberTheory.Transcendence.LoopD.DQual :=
  @OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.LoopD.DRigid.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.DQual.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled)
