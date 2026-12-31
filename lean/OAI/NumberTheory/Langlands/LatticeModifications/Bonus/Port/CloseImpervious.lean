module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Impervious
public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-!
# Closure: economic invariance on ordinary or short days
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}] (P : Port K T)

theorem impervious {k}
    (h : P.bill.Production P.F.cone k) : P.Impervious := by
  have := haveCanvasLaw
  have := haveCastLaw
  exact P.impervious_prod h

theorem impervious_age {p s d}
    (h : P.x.Age P.U p s d P.F P.m) : P.Impervious := by
  have := DayLaw.proved
  exact P.impervious h.prod

theorem impervious_short {p s d}
    (h : P.x.ShortDay P.U p s d P.F P.m) : P.Impervious := by
  have := SiestaLaw.proved
  exact P.impervious (SiestaLaw.sheen h).1.toProduction

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
