module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip
public import OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
public import OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Disk
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Step
public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPBasic
public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpec
public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpecial
public import OAI.NumberTheory.Transcendence.Exponential.Peak.PeriodSpec
public import OAI.NumberTheory.Transcendence.Exponential.R2.PathSpec
public import OAI.NumberTheory.Transcendence.Exponential.R2.Polynomial
public import OAI.NumberTheory.Transcendence.Exponential.R2.Spec
public import OAI.NumberTheory.Transcendence.Exponential.RR.FArch
public import OAI.NumberTheory.Transcendence.Exponential.RR.FSelected
public import OAI.NumberTheory.Transcendence.Exponential.RR.FShrinking
public import OAI.NumberTheory.Transcendence.Exponential.RR.FSpec
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSmart
public import OAI.NumberTheory.Transcendence.Exponential.RR.KStatement
public import OAI.NumberTheory.Transcendence.Exponential.RR.SCore
public import OAI.NumberTheory.Transcendence.Exponential.RR.SSmart
public import OAI.NumberTheory.Transcendence.Exponential.RR.SSpec
public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Arch
public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing
public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Finite
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Center
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Core
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Extended
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopBook
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopEdges
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopSpec
public import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Score
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Statement
import OAI.NumberTheory.Transcendence.Arith.Geometry.ClipBoth
import OAI.NumberTheory.Transcendence.Arith.Scale.Quotient
import OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import OAI.NumberTheory.Transcendence.Curves.RCost.Height
import OAI.NumberTheory.Transcendence.Curves.Taylor.StepProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.UltraDisk
import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaPeriod
import OAI.NumberTheory.Transcendence.Exponential.Fields.EPConj
import OAI.NumberTheory.Transcendence.Exponential.Peak.Reach
import OAI.NumberTheory.Transcendence.Exponential.Peak.Recursion
import OAI.NumberTheory.Transcendence.Exponential.R2.Path
import OAI.NumberTheory.Transcendence.Exponential.R2.PolynomialProof
import OAI.NumberTheory.Transcendence.Exponential.R2.Reduction
import OAI.NumberTheory.Transcendence.Exponential.RR.FFinish
import OAI.NumberTheory.Transcendence.Exponential.RR.FRun
import OAI.NumberTheory.Transcendence.Exponential.RR.KProof
import OAI.NumberTheory.Transcendence.Exponential.RR.SAccuracy
import OAI.NumberTheory.Transcendence.Exponential.RR.SConclusion
import OAI.NumberTheory.Transcendence.Exponential.RR.SResponse
import OAI.NumberTheory.Transcendence.Exponential.Transfer.ArchProof
import OAI.NumberTheory.Transcendence.Exponential.Transfer.BackingProof
import OAI.NumberTheory.Transcendence.Exponential.Transfer.FiniteProof
import OAI.NumberTheory.Transcendence.Exponential.Transport.CenterSupply
import OAI.NumberTheory.Transcendence.Exponential.Transport.ExtendedProof
import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopInstantiate
import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopPassages
import OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay
import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakFourier
import OAI.NumberTheory.Transcendence.Exponential.Transport.RelayTransfer
import OAI.NumberTheory.Transcendence.Exponential.Transport.Result
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import OAI.NumberTheory.Transcendence.Proofs.ExponentialIndependence
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence
import OAI.NumberTheory.Transcendence.Proofs.MultiplicativeRelations
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials

/-! # Exponential Pi -/

public section

theorem OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.ScaleExistence.assembled :
    OAI.NumberTheory.Transcendence.Arith.ScaleExistence :=
  @OAI.NumberTheory.Transcendence.Arith.assemblyStepScaleExistence

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Grading :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.ScaleExistence.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Conjugation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Conjugation :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Conjugation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Cosets.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Cosets :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Cosets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.ExceptionalLine.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.ExceptionalLine :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.ExceptionalLine.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.ExpElliptic.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.ExpElliptic :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.ExpElliptic.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CMNormalization.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.CMSeparation.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Trig.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Trig :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Trig.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExceptionalLine.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.GammaApplications.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.GammaApplications :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.GammaApplications.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.GammaLabels.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Trig.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExceptionalLine.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.BetaElliptic.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.BetaElliptic :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.BetaElliptic.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMModel.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.GammaEllipticExamples.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.GammaEllipticExamples :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.GammaEllipticExamples.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.BetaElliptic.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpElliptic.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Labels.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Labels :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Labels.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.LatticeCriterion.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.LatticeCriterion :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.LatticeCriterion.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.PairTheorem.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.PairTheorem :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.PairTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Powers.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Powers :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Powers.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpElliptic.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.PrimesExample.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.PrimesExample :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.PrimesExample.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpGrading.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.ExpElliptic.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.RationalTheorem.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.RationalTheorem :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.RationalTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.LatticeCriterion.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.Support.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.Support :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.Support.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EP.Grading.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.R2.PathTheorem.assembled :
    OAI.NumberTheory.Transcendence.Exponential.R2.PathTheorem :=
  @OAI.NumberTheory.Transcendence.Exponential.R2.PathTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.HybridTransfer.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.DQual.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.CurveType.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.R2.Archimedean.assembled :
    OAI.NumberTheory.Transcendence.Exponential.R2.Archimedean :=
  @OAI.NumberTheory.Transcendence.Exponential.R2.Archimedean.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PeakPath.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.R2.PathTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.R2.PolynomialTester.assembled :
    OAI.NumberTheory.Transcendence.Exponential.R2.PolynomialTester :=
  @OAI.NumberTheory.Transcendence.Exponential.R2.PolynomialTester.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.R2.Archimedean.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.LiftKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.LiftKit :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.assemblyStepLift
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.K.Smart.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.K.Smart :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.K.Smart.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.LiftKit.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.K.Kit.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.K.Kit :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.K.Kit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.K.Smart.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.S.AccuracyCore.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.S.AccuracyCore :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.S.AccuracyCore.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.RR.S.ResponseCore.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.S.ResponseCore :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.S.ResponseCore.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.RR.S.Engine.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.S.Engine :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.S.Engine.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.RR.S.AccuracyCore.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.S.ResponseCore.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.Arch.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.Arch :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.Arch.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.K.Kit.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.S.Engine.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.OnCover.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.OnCover :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.OnCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.Arch.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.General.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.General :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.General.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.OnCover.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.S.Smart.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.S.Smart :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.S.Smart.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.RR.S.AccuracyCore.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.S.ResponseCore.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.ArchSmart.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.ArchSmart :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.ArchSmart.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.K.Kit.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.K.Smart.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.S.Smart.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.Selected.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.Selected :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.Selected.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.ArchSmart.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.Plus.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.Plus :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.Plus.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.Selected.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.Certificate.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.Certificate :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.Certificate.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.Claim.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.Claim :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.Claim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.General.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.Plus.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.Certificate.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.RR.F.StrongClaim.assembled :
    OAI.NumberTheory.Transcendence.Exponential.RR.F.StrongClaim :=
  @OAI.NumberTheory.Transcendence.Exponential.RR.F.StrongClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.Claim.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.RR.F.Selected.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transfer.Archimedean.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transfer.Archimedean :=
  @OAI.NumberTheory.Transcendence.Exponential.Transfer.Archimedean.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Flat.Laws.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing.EPArch.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing.EPArch :=
  @OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing.EPArch.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Transfer.Archimedean.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transfer.FinitePrime.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transfer.FinitePrime :=
  @OAI.NumberTheory.Transcendence.Exponential.Transfer.FinitePrime.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Flat.Laws.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing.EPFinite.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing.EPFinite :=
  @OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing.EPFinite.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Transfer.FinitePrime.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.CenterSupply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.CenterSupply :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.CenterSupply.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.Transfer :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.CenterSupply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Line.PathSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Facts.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Facts :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Facts.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip.assembled.{«u», «v», «w»} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip.{«u», «v», «w»} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip.assemblyStep.{«u», «v», «w»}

theorem OAI.NumberTheory.Transcendence.Curves.Cover.StepKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.StepKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Step.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.LiftKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip.assembled.{0, 0, 0})

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Wiring.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Wiring :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Wiring.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.StepKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.BookRule.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.BookRule :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.BookRule.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Wiring.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Drive.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Drive :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Drive.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.DiskKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.BookRule.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Facts.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.Loop.Drive.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.PeakPeriods.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PeakPeriods :=
  @OAI.NumberTheory.Transcendence.Exponential.PeakPeriods.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurvePathGeneration.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterExists.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterExists :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterExists.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Heights.Square.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PeakGeometry.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterReady.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterReady :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterReady.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PeakGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip.assembled.{0, 0, 0})

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.PeakPeriods.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterExists.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.AdapterReady.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.FamilyTransport.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.FamilyTransport :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.FamilyTransport.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.HybridTransfer.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.CurveType.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.Transfer.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Transport.TransportTheorem.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Transport.TransportTheorem :=
  @OAI.NumberTheory.Transcendence.Exponential.Transport.TransportTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.HybridTransfer.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.CurveType.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.Transfer.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady.assembled)
