module

public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
public import OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.ED.Standard
public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
public import OAI.NumberTheory.Langlands.Choral
public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.Harmonic.MotionPanels
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Spine
import OAI.NumberTheory.Langlands.Harmonic.Tight
import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.ManyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Refs

/-!
# Actual cohomology package
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions ED Forms
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveLevelScores.proved HaveHarmonic.proved

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

local notation "lvl " t:max => (Level.full (T := t))

theorem tightForms : T.harmonic.TightForms := by
  exact T.harmonic.tightForms_of_timeDecomp (Wave.decomp T.heightRep)

theorem choral : (lvl T).Choral (lvl T).metering := by
  exact T.choral_spine Detection.many_spine (Level.refs_spine T)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
