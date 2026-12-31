module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pin

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.PinProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactArc.CompactArc

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HavePin.proved : HavePin := by
  exact @HavePin.make HaveCompactArc.proved HaveMixed.proved
    (@Arith.HaveGroupingKit.grouping Arith.haveGroupingKit)

end OAI.NumberTheory.Langlands.FundamentalCurve
