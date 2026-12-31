module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PlumbProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure

/-! Closure: the plumb draw. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem plumbAxleLaw {R : Roster} (S : Shape R) : PlumbAxleLaw S := by
  have := AG.chartDim R.k
  have := R.toGround.meadowQPTheorem
  have := roomLawTheorem R
  have := wingIsolationTheorem R
  have := Concrete.orbitLaw S
  exact provePlumbAxleLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
