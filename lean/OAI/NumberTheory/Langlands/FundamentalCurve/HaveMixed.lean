module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Mixed

/-! Mixed overlap on windows with tangent kernels. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

/-- Mixed tape overlap law in any tower. -/
class HaveMixed : Prop extends HaveContact where
  mixedLaw {B : Base} [B.Valid] {T : Tower B} [T.Valid] (L : T.Level)
    {r} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    (v) (e) (x : L.CompactPt) (hx : x.label = v) :
    Contact.MixedLaw x (L.compactPt v e) t.mult (L.mixedOverlap x.pt l e)

namespace Tower.Level
export HaveMixed (mixedLaw)
end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve
