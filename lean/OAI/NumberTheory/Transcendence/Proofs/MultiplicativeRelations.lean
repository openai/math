module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Geo.An.GeometrySpec
public import OAI.NumberTheory.Transcendence.MixedTate.CurveDrive
public import OAI.NumberTheory.Transcendence.MixedTate.CurveType
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classification
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.World
public import OAI.NumberTheory.Transcendence.Mobile.Spec
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Growth
import OAI.NumberTheory.Transcendence.Curves.Capture
import OAI.NumberTheory.Transcendence.Drive.Path
import OAI.NumberTheory.Transcendence.Geo.An.Propagation
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiMatrices
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Engine
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Transfer
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof
import OAI.NumberTheory.Transcendence.Mobile.Transfer
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials

/-! # Multiplicative Relations -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.HybridTransfer.assembled :
    OAI.NumberTheory.Transcendence.Arith.HybridTransfer :=
  @OAI.NumberTheory.Transcendence.Arith.Dioph.assemblyStepHybrid

theorem OAI.NumberTheory.Transcendence.Mobile.AmpPrinciple.assembled :
    OAI.NumberTheory.Transcendence.Mobile.AmpPrinciple :=
  @OAI.NumberTheory.Transcendence.Mobile.AmpPrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Principle.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.AmpLaw.assembled :
    OAI.NumberTheory.Transcendence.LoopD.AmpLaw :=
  @OAI.NumberTheory.Transcendence.LoopD.AmpLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.Mobile.AmpPrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.DAmp.assembled :
    OAI.NumberTheory.Transcendence.LoopD.DAmp :=
  @OAI.NumberTheory.Transcendence.LoopD.DAmp.assemblyStep
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.AmpLaw.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQuant :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQuant
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.CurveDriveSpec.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.CurveDriveSpec :=
  @OAI.NumberTheory.Transcendence.Curves.assemblyStepCurveDrive
    (@OAI.NumberTheory.Transcendence.Curves.LoopCapture.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQuant.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.CurveType.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.CurveType :=
  @OAI.NumberTheory.Transcendence.MixedTate.CurveType.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.HybridTransfer.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.DAmp.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.CurveDriveSpec.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.GeometricConn.assembled :
    OAI.NumberTheory.Transcendence.Analytic.GeometricConn :=
  @OAI.NumberTheory.Transcendence.Analytic.GeometricConn.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic.GeoConn.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic.GeoConn :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic.GeoConn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.GeometricConn.assembled)
