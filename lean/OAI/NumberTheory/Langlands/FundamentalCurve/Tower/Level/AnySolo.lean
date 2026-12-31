module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.OpenSolo
public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.ED.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Portable
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.Solo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureUnary
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage

/-! Unary FC pairing at the actual points, with arbitrary scalar. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms
open scoped ED.Standard Forms.Actual

attribute [local instance] HaveCompact.proved HaveLevelScores.proved
attribute [local instance] haveOmega

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Algebra K0 B.k]

public theorem xSolo_any (L : T.Level) (o) : L.XSolo L.harmonic o := by
  refine Actual.portable B (fun P =>
    P.plays L.xDeck (L.game.xSetup L.score o) L.harmonic L.divDeg) ?_ ?_
  · intro α compat P fr ht acc pull surj
    exact (stackFC_spine L o).xSolo
  · exact fun P => P.plays_reverse.mp

public theorem cSolo_any (o) : (full (T := T)).CSolo T.harmonic o := by
  let L : T.Level := full
  refine Actual.portable B (fun P =>
    P.plays L.cDeck (L.game.cSetup true L.score o) L.harmonic L.divDeg) ?_ ?_
  · intro α compat P fr ht acc pull surj
    exact (curveFC_spine o).cSolo
  · exact fun P => P.plays_reverse.mp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
