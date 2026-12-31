module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mask

import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureLevels
import OAI.NumberTheory.Langlands.FundamentalCurve.MaskProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePin.Pin
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTight.Tight

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveMask.proved : HaveMask := by
  exact @HaveMask.make HavePin.proved HaveLevelContact.proved HaveTight.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
