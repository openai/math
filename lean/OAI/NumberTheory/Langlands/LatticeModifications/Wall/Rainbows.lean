module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Diadem
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Penthouse
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutters
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureRainy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Color

/-!
# Closure: Rainbows
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem rainbows {R : Roster} (S : Shape R) : Rainbows S := by
  have := rainy R
  have := colorAPI R
  have := J.haveValid
  have := AG.chowField R.k R.p
  have := AG.chartedAPI R.k
  have := wetAPI R
  have := rainGuttersClosed R
  open scoped Concrete in
    exact diadem S S.affine_top S.atlas_pqp (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => rainFlicker _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
