module

public import OAI.NumberTheory.Langlands.Law.Classic
import OAI.NumberTheory.Langlands.Law.HubProof
import OAI.NumberTheory.Langlands.Law.Optim.ClassicProof
import OAI.NumberTheory.Langlands.Law.LinearEval
import OAI.NumberTheory.Langlands.Law.Balance
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.NumberTheory.Langlands.Law.Swap.Closure
import OAI.NumberTheory.Langlands.Law.ComparisonClosure
import OAI.NumberTheory.Langlands.Law.Pivot.Closure

namespace OAI.NumberTheory.Langlands.Law.Optim

variable [Serre.Available.{0}]

public instance classic : ClassicAPI := by
  let : Conic := ⟨fun h k => h.closed_add k, fun h _ k => h.closed_smul k⟩
  let : Hub.API := Hub.prove (fun hs => shiftBalance hs)
  exact proveClassic

end OAI.NumberTheory.Langlands.Law.Optim
