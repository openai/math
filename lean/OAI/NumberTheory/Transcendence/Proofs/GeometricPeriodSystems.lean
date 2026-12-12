module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
public import OAI.NumberTheory.Transcendence.Groups.RSys.EquationDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Established
public import OAI.NumberTheory.Transcendence.MumfordTate.G.HeightDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Results
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Equation
import OAI.NumberTheory.Transcendence.Groups.RSys.Goursat
import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate
import OAI.NumberTheory.Transcendence.MumfordTate.F.Classes
import OAI.NumberTheory.Transcendence.MumfordTate.G.Height
import OAI.NumberTheory.Transcendence.MumfordTate.G.Hodge
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Geometric Period Systems -/

public section

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.MTInterpretation.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.MTInterpretation :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.MTInterpretation.assemblyStep

theorem OAI.NumberTheory.Transcendence.Groups.TensorEquationTheorem.assembled :
    OAI.NumberTheory.Transcendence.Groups.TensorEquationTheorem :=
  @OAI.NumberTheory.Transcendence.Groups.TensorEquationTheorem.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.MTInterpretation.assembled)
    (@OAI.NumberTheory.Transcendence.Groups.Chevalley.assembled)
    (@OAI.NumberTheory.Transcendence.Groups.StructureTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Groups.TensorEquationTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.{«u»} :=
  @OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Groups.Chevalley.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedResults.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedResults :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedResults.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.HeightClaim.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.HeightClaim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.HeightClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedHeight.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedHeight :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedHeight.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.D.Claim.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.HeightClaim.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.F.ClassTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.F.ClassTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.ClassTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Groups.Chevalley.assembled)
    (@OAI.NumberTheory.Transcendence.Groups.StructureTheory.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedInputs.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedResults.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedHeight.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.F.ClassTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.ModelReady.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.Groups.TorusTheory.assembled :
    OAI.NumberTheory.Transcendence.Groups.TorusTheory :=
  @OAI.NumberTheory.Transcendence.Groups.TorusTheory.assemblyStep
