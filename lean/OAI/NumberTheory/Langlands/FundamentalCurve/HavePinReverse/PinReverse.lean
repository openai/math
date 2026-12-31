module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PinReverse

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.PinProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactArc.CompactArc

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HavePinReverse.proved : HavePinReverse := by
  exact @HavePinReverse.make HaveCompactArc.proved HaveMixed.proved LevelSourceAPI.proved
    (@Arith.HaveGroupingKit.grouping Arith.haveGroupingKit)

end OAI.NumberTheory.Langlands.FundamentalCurve
