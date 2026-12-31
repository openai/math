module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Cross
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestShort
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# Closure: packet comparisons
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

theorem crossing {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) : Crossing P π := by
  have := DG.roofLaw
  have := paintLaw
  have k := hall P h
  exact Cross.cross k.ready.dock (k.showAt (PaintLaw.freeArsenal P h)) (k.showAt a)

theorem shortCrossing {p s d} (h : P.x.ShortDay P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) : Crossing P π := by
  have := DG.roofLaw
  have k := (shortBundle P h).2
  exact Cross.cross k.ready.dock (k.showAt (short P h).2.1) (k.showAt a)

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
