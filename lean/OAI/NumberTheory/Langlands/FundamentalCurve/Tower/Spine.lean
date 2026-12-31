module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.Choral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reference
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.RingInputs
import OAI.NumberTheory.Langlands.HeckeLFunctions.AllTests
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Power
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.PatinaBase
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic

/-!
# Cohomology FC-spine activation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions ED Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]

local notation "lvl " t:max => (Level.full (T := t))

variable [(lvl T).CoreScores] [(lvl T).CompactLaws]

theorem choral_spine
    (many : Detection.Many (lvl T) (lvl T).metering)
    (refs : (lvl T).metering.Refs (lvl T).divDeg) : (lvl T).Choral (lvl T).metering := by
  have := HaveHarmonic.proved
  have := Wave.traceAPI
  have : Wave.AllTests T.harmonic.toHilbRep := T.heightAllTests
  have analytic : T.harmonic.PowerAnalytic :=
    T.harmonic.powerAnalytic T.hasLine (graphOp_traceClass T.harmonic)
  have power (o) := Level.powerFC_many o many
  have p := power (lvl T).numbered
  have := p.divPull
  have := HaveCurve.proved
  have := haveOmega B.k
  refine Level.choral_from analytic power ?_ ((lvl T).curveGlobal true true)
  exact (lvl T).metering.patina (lvl T).divDeg p.plays.curve.enabled.valid p.florid refs
    analytic.criterion analytic.smooth_real

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
