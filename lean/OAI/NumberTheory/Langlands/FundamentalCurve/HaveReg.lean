module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Cutoff

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveReg : Prop extends EnoughLocal where
  [tails : HaveTails]
  absolute {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Reg.Absolute T.K
  laws {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Reg.Laws T.K
  cutoff {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Reg.Cutoff T.K
  archMass {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Reg.ArchMass T.K

attribute [instance] HaveReg.tails HaveReg.absolute HaveReg.laws HaveReg.cutoff

end OAI.NumberTheory.Langlands.FundamentalCurve
