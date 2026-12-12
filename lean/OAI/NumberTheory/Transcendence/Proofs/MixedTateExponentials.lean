module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Independence
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Normal
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theorem
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MixedTate.Period
public import OAI.NumberTheory.Transcendence.MixedTate.PeriodTheorem
public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Spec
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
import OAI.NumberTheory.Transcendence.MixedTate.CombinedInput
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Capstone
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classification
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PlaneBridge
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiMatrices
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Triple
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series
import OAI.NumberTheory.Transcendence.MixedTate.MT.Focus
import OAI.NumberTheory.Transcendence.MixedTate.MT.Perform
import OAI.NumberTheory.Transcendence.MixedTate.Plane.Theory
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.MultiplicativeRelations
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-! # Mixed Tate Exponentials -/

public section

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.MZVSeries.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.MZVSeries :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.MZVSeries.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticClassification.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticClassification :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticClassification.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic.GeoConn.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.ExtendContinuous.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.MTLogs.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.MTLogs :=
  @OAI.NumberTheory.Transcendence.MixedTate.MTLogs.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.Example.KummerFrames.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CombinedInput.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CombinedInput :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CombinedInput.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.OneKummerTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MZVOverOne.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTLogs.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.PeriodMZV.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.MZVSeries.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.TateShort.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.OneGeometric.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.GeometricGeneric.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Plane.Theory.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Plane.Theory :=
  @OAI.NumberTheory.Transcendence.MixedTate.Plane.Theory.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PlaneBridge.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PlaneBridge :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PlaneBridge.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.Transcendence.RealizationTheory.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.NormalTheory.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.NormalTheory :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.NormalTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.ExtendContinuous.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic.GeoConn.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodTheorem.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodTheorem :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CombinedInput.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Plane.Theory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PlaneBridge.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.NormalTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticClassification.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.TripleTheory.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.TripleTheory :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.TripleTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Plane.Theory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PlaneBridge.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.NormalTheory.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.MTKummer.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.MTKummer :=
  @OAI.NumberTheory.Transcendence.MixedTate.MTKummer.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.MT.Ensemble.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTLogs.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.JointAmbient.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.JointAmbient :=
  @OAI.NumberTheory.Transcendence.MixedTate.JointAmbient.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.GeometricGeneric.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.OneKummerTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.OneGeometric.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.ShortF1.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTGeo.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTKummer.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTFrames.assembled)

theorem OAI.NumberTheory.Transcendence.Groups.LieTheory.assembled :
    OAI.NumberTheory.Transcendence.Groups.LieTheory :=
  @OAI.NumberTheory.Transcendence.Groups.LieTheory.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.PeriodOverlap.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.PeriodOverlap :=
  @OAI.NumberTheory.Transcendence.MixedTate.PeriodOverlap.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.JointAmbient.assembled)
