module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
public import OAI.NumberTheory.Langlands.AG.Calibration
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Winter
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry

/-!
# Smooth regular atlas on palette

-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall
open scoped AG.Concrete

theorem reel_regular {R : Roster} [Subsingleton R.I] {S : Shape R}
    {a : ℕ} {q : Eon} (h : q.Valid S a) (_b : S.Bright q.l)
    (i : R.I) (α : Type) [Finite α] :
    SmoothAtlas R.p (h.node i α).space ∧ Flat (h.node i α).gd.src := by
  have := chowField R.k R.p
  have := chartedAPI R.k
  have := wrapAPI R.k
  have := landAPI S
  have := scanAPI R
  have ice := h.ice _b i α
  obtain ⟨d,hd⟩ := ice.smooth
  exact ⟨ice.bead.smooth ice.obj hd, ice.floor.flat⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
