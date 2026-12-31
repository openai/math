module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sundog
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Corona
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.Spool
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rainbows
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SignClosure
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

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Filter
variable {R : Roster} {S : Shape R}

lemma eclipse (S : Shape R) : ∀ᶠ a in atTop, S.Eclipses a := by
  open scoped LatticeModifications.Concrete in
    exact S.eclipses_eventually

theorem Film.sun {D : Setting R} (X : Film D S)
    (ok : X.screen.Valid) (cy : Charted X.Y.space) : X.Temperate ∧ X.Sundog := by
  have := rainy R
  have := colorAPI R
  have := J.haveValid
  have := chowField R.k R.p
  have := chartedAPI R.k
  have := chartDim R.k
  have := wetAPI R
  have := rainGuttersClosed R
  open scoped LatticeModifications.Concrete in
    have := rainFlicker (R.arrow Set.univ)
    refine ⟨X.temperate_proof (rainbows S) (fun h => (Shape.SignLaw.pqp h).charted) ok cy,?_⟩
    exact sundog_proof S.affine_top (rainbows S)
      (fun h => (Shape.SignLaw.pqp h).charted) X ok cy

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
