module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Spec
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEval

/-!
# Concord closure

For purpose and relation to the paper (particularly the trace comparison
and the category of tests).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

public theorem Bonus.Port.concord (P : Bonus.Port K T) {p s d}
    (h : P.x.Age P.U p s d P.F P.m) : P.Concord s := by
  have := haveCastLaw
  have := ZenithLaw.proved
  have := FullTest.paintLaw
  have st := (ZenithLaw.polished h).toProduction.toStocked
  exact WhFull.Concord.of_bridge (P.unity h)
    (fun _ _ => WhFull.Concord.rank_bridge st.basic.bank st.cast)
    (fun _ a => FullTest.PaintLaw.armed P h a)

end OAI.NumberTheory.Langlands.LatticeModifications
