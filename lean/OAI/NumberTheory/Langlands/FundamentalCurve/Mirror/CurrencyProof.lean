module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Currency
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Pocket.Change

/-! Stop coins. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion

public theorem currency
    [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws]
    [Random.API] [Degree.EnergyAPI.{0}] : Currency where
  coin := by
    intro M N C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ W O _ hw h ho j
    obtain ⟨p⟩ := Pocket.create h ho
    obtain ⟨X,Y,g,hx,hg⟩ := Signal.Glitter.create hw
    exact ⟨_,_,p.pay h hx hg j⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
