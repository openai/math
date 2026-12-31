module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Selvedge
import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Gleam
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEval
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling

/-!
# Reprinting: closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax
open Bonus Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

theorem selvedge (P : Port K T) {p s d}
    (age : P.x.Age P.U p s d P.F P.m) :
    Selvedge P p s := by
  have := haveCanvasLaw
  have := ZenithLaw.proved
  have := FullTest.paintLaw
  have := FullTest.surfaceLaw
  have := PIT.gridLaw
  have := PIT.Forge.wheelLaw
  exact Selvedge.build age
    (ZenithLaw.polished age).toStocked (P.embroidered age)
    (fun m Y y => (age.eval m Y y).1)

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
