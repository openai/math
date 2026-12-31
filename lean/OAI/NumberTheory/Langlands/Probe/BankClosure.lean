module

public import OAI.NumberTheory.Langlands.BankAPI
import OAI.NumberTheory.Langlands.BankProof
import OAI.NumberTheory.Langlands.Probe.FrontClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.LinearClosure

namespace OAI.NumberTheory.Langlands.Probe

public theorem bankAPI_closed : BankAPI := by
  exact @bankAPI frontAPI_closed inferInstance BUP.law_closed

end OAI.NumberTheory.Langlands.Probe
