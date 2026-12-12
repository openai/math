module

public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModel
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorDetection
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.EichlerTransport
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaBridge
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaKSInputs
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaReady
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaRestriction
import OAI.NumberTheory.Transcendence.Arith.Local.KW
import OAI.NumberTheory.Transcendence.Geo.Cycle.Construct
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Family
import OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspHodge
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorDetectionProof
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateTest
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupVelocity
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaKSAssembly
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodSystems
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates

/-! # Comparison And Motives -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.Local.KWTwo.assembled :
    OAI.NumberTheory.Transcendence.Arith.Local.KWTwo :=
  @OAI.NumberTheory.Transcendence.Arith.Local.KWTwo.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.LevelOneTwist.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.LevelOneTwist :=
  @OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.LevelOneTwist.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupBridge.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupBridge :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupBridge.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Local.KWTwo.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.LevelOneTwist.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Detection.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Detection :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Detection.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})
    (@OAI.NumberTheory.Transcendence.LogFam.CohFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.DRComparison.assembled)
    (@OAI.NumberTheory.Transcendence.ArtinKit.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate.HasAnnulusTests.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate.HasAnnulusTests :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate.HasAnnulusTests.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.ReadyKit.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.ReadyKit :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.ReadyKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.Extraction.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate.HasAnnulusTests.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModels.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModels :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModels.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.ExtendContinuous.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurvePackages.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Models.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Models :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Models.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModels.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Modular.PeriodsGal.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Modular.PeriodsGal :=
  @OAI.NumberTheory.Transcendence.MixedTate.Modular.PeriodsGal.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.Extraction.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Models.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler.TransportAll.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler.TransportAll :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler.TransportAll.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.EichlerTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.PeriodsGal.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.EichlerInput.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.EichlerInput :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.EichlerInput.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler.TransportAll.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.Bridge.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.Bridge :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.Bridge.assemblyStep
    (@OAI.NumberTheory.Transcendence.Cell.Frames.Existence.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled)
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModels.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.EichlerInput.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupBridge.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.KSInputs.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.KSInputs :=
  @OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.KSInputs.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ConjJump.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.SysTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.Deep.PP.ModelCrystalline.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Detection.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.ReadyKit.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.Bridge.assembled)

theorem OAI.NumberTheory.Transcendence.CycleBettiBase.assembled :
    OAI.NumberTheory.Transcendence.CycleBettiBase :=
  @OAI.NumberTheory.Transcendence.CycleBettiBase.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.Purity.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
