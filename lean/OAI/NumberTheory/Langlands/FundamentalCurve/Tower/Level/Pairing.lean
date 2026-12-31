module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelPairing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained
public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
public import OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.ED.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureUnary

import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage

/-! FC pairing and descent: actual scalar specialization.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveLevelScores.proved

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

public theorem stackFC (L : T.Level) (o) : L.StackFC L.metering o := by
  exact stackFC_spine L o

public theorem curveFC (o) :
    (full (T := T)).CurveFC (full (T := T)).metering o := by
  exact curveFC_spine o

/-- fc:fm:theorem and fc:pairing:theorem (all levels). -/
public theorem pairingTheorem (L : T.Level) : L.XPairing L.numbered L.harmonic := by
  let := haveOmega B.k
  exact (L.stackFC _).pairing

/-- fc:descent:theorem (full). -/
public theorem descentTheorem :
    (full (T := T)).CPairing (full (T := T)).numbered (full (T := T)).harmonic := by
  let := haveOmega B.k
  exact (curveFC _).pairing

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
