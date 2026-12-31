module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! Noncompact (wandering) orbits really occur. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveEscape : Prop where
  escape {B : Base} [B.Valid] {T : Tower B} [T.Valid] (L : T.Level) :
    ∃ x : L.Pt, ¬ IsCompact (MulAction.orbit L.Z x)

end OAI.NumberTheory.Langlands.FundamentalCurve
