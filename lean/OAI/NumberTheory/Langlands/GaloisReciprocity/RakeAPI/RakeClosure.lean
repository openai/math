module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RakeAPI.Rake
import OAI.NumberTheory.Langlands.GaloisReciprocity.Scrape
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts

/-! Closure of RakeAPI. Depends on upstream closures. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Arith FundamentalCurve

theorem RakeAPI.proved : RakeAPI := by
  have := ActiveTapeAPI.proved
  have := ChamberGrade.proved
  have := RedSpTensor.proved
  have := EvalRank.proved
  have := HaveContact.proved
  exact RakeAPI.template

end OAI.NumberTheory.Langlands.GaloisReciprocity
