module

public import OAI.NumberTheory.Langlands.Prior
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureLevels
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Guard
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure

/-! Closure: guard after prior. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveContactGuard.proved : HaveContactGuard := by
  let := Contact.Legwork.proved
  let := argument_grade
  let := HaveLevelContact.proved
  apply Contact.guards
  let := braidPrepTheory
  intro B _ T _ q r t l hl A E ha he
  exact ⟨(braidPrep hl.speaks).add ha.regular he.regular, ha.lsc.add he.lsc⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
