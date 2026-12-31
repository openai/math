module

public import OAI.NumberTheory.Langlands.Law.Main
public import OAI.NumberTheory.Langlands.Law.Shift
import OAI.NumberTheory.Langlands.Law.LinearEval
import OAI.NumberTheory.Langlands.Law.Crossing
import OAI.NumberTheory.Langlands.Law.Balance
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.NumberTheory.Langlands.Law.Swap.Closure
import OAI.NumberTheory.Langlands.Law.Pivot.Closure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

namespace OAI.NumberTheory.Langlands.Law

public instance conic : Conic := by
  exact ⟨fun h k => h.closed_add k, fun h _ k => h.closed_smul k⟩

public instance joinAPI : JoinAPI := by
  exact ⟨fun hs => join_crossing (shiftBalance hs) hs⟩

end OAI.NumberTheory.Langlands.Law
