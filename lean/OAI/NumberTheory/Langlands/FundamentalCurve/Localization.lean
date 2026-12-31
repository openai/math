module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Localization
public import OAI.NumberTheory.Langlands.BraidDepth
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveContactGuard.Guard
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure

/-! P2 20.3 targets (in addition to HaveContact etc.). -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem Tower.Level.localization
    {B : Base} [B.Valid] {T : Tower B} [T.Valid] (L : T.Level) :
    L.Localization := by
  let := haveWave
  let := HaveContact.proved
  exact L.localization_of_have

theorem HaveBraidDepth.proved : HaveBraidDepth := by
  exact @braidDepth braidPrepTheory HaveContactGuard.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
