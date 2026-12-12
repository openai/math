module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice
public import OAI.NumberTheory.Transcendence.Curves.Scheme.Paths
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Form
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.Geo.An.GeometrySpec
public import OAI.NumberTheory.Transcendence.Geo.Theta.Arithmetic
public import OAI.NumberTheory.Transcendence.Geo.Theta.Realize
public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AVUVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Appell
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Atiyah
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.Arith.Geometry.Count
import OAI.NumberTheory.Transcendence.Curves.Scheme.GenerationStep
import OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Observable
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Polar
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rectangle
import OAI.NumberTheory.Transcendence.Geo.An.Algebraize
import OAI.NumberTheory.Transcendence.Geo.An.Chow
import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Propagation
import OAI.NumberTheory.Transcendence.Geo.Theta.Marking
import OAI.NumberTheory.Transcendence.Geo.Theta.Spread
import OAI.NumberTheory.Transcendence.MixedTate.AV.AppellProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.UVEProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.XConnectivity
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons

/-! # Periods And Approximation -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.CurvePathGeneration.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurvePathGeneration :=
  @OAI.NumberTheory.Transcendence.Curves.CurvePathGeneration.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.FibreConnectivity.assembled :
    OAI.NumberTheory.Transcendence.AGp.FibreConnectivity :=
  @OAI.NumberTheory.Transcendence.AGp.FibreConnectivity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.ExpTheory :=
  @OAI.NumberTheory.Transcendence.AGp.ExpTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.FibreConnectivity.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.SmoothChow.assembled :
    OAI.NumberTheory.Transcendence.Analytic.SmoothChow :=
  @OAI.NumberTheory.Transcendence.Analytic.SmoothChow.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.assembled :
    OAI.NumberTheory.Transcendence.Analytic.ParamSmooth :=
  @OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.assembled :
    OAI.NumberTheory.Transcendence.Analytic.PropagateConnected :=
  @OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.assemblyStep

theorem OAI.NumberTheory.Transcendence.Theta.RealizePoints.assembled :
    OAI.NumberTheory.Transcendence.Theta.RealizePoints :=
  @OAI.NumberTheory.Transcendence.Theta.RealizePoints.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothChow.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.assembled)

theorem OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled :
    OAI.NumberTheory.Transcendence.Theta.Algebraize :=
  @OAI.NumberTheory.Transcendence.Theta.Algebraize.assemblyStep
    (@OAI.NumberTheory.Transcendence.Theta.RealizePoints.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.GonLaws.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Arith.GonLaws.{«u»} :=
  @OAI.NumberTheory.Transcendence.Arith.GonLaws.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Arith.GonLaws.assembled.{«u»})

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform.assembled)

theorem OAI.NumberTheory.Transcendence.Theta.LiftRatio.assembled :
    OAI.NumberTheory.Transcendence.Theta.LiftRatio :=
  @OAI.NumberTheory.Transcendence.Theta.LiftRatio.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothChow.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding.assembled :
    OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding :=
  @OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothChow.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.assembled :
    OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap :=
  @OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.HomTheory :=
  @OAI.NumberTheory.Transcendence.AGp.HomTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic :=
  @OAI.NumberTheory.Transcendence.Theta.assemblyStepCMArithmetic
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Theta.LiftRatio.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.AppellTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.AppellTheory :=
  @OAI.NumberTheory.Transcendence.AGp.AppellTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.AtiyahTheory :=
  @OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.AppellTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.RectFamily.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.RectFamily :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.RectFamily.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType.assemblyStep

theorem OAI.NumberTheory.Transcendence.AGp.GeometryTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.GeometryTheory :=
  @OAI.NumberTheory.Transcendence.AGp.GeometryTheory.assemblyStep

theorem OAI.NumberTheory.Transcendence.AGp.AVUVETheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.AVUVETheory :=
  @OAI.NumberTheory.Transcendence.AGp.AVUVETheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.assembled)

theorem OAI.NumberTheory.Transcendence.UVETheory.assembled :
    OAI.NumberTheory.Transcendence.UVETheory :=
  @OAI.NumberTheory.Transcendence.UVETheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.AVUVETheory.assembled)
