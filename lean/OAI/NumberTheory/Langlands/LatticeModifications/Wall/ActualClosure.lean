module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerChart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerCharts
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fortnight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Penthouse
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutters
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Color

/-! # Actual labels closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem actualLaws {R : Roster} (S : Shape R) : ActualLaw S ∧ HighNoon S ∧ FewDays S := by
  have := colorAPI R
  have := J.haveValid
  have := wetAPI R
  have := rainGuttersClosed R
  open scoped Concrete in
    exact actualTrio S S.affine_top (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => rainFlicker _)

theorem actualLaw {R : Roster} (S : Shape R) : ActualLaw S :=
  (actualLaws S).1

theorem fewDays {R : Roster} (S : Shape R) : FewDays S :=
  (actualLaws S).2.2

theorem markerChartLaw {R : Roster} (S : Shape R) : MarkerChartLaw S := by
  open scoped Concrete in
    exact HighNoon.markerChartLaw (actualLaws S).2.1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
