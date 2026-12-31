module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Fleet
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WarmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BlinkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LamplightCrossClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OverClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.AG.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CanalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LugInkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SoundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.OverHall

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

attribute [local instance]
  landAPI chartedAPI crownAPI plateauAPI scanAPI screenAPI blinkLaw vNearAPI

theorem wt_fleet [ReelBase R] [Subsingleton R.I] (S : Shape R) :
    WT.Fleet S := by
  have := chowField R.k R.p
  obtain ⟨_,_,-,_,_,_⟩ := wt_basis R
  let : WT.OverHallAPI R := ⟨by
    intro S _ _ _ _ _ b v hv s D a q h i k le mi bl
    exact WT.over_hall b v hv s D k le mi bl ⟨q,h,le_rfl⟩⟩
  constructor
  · exact charged_sound R
  all_goals infer_instance

end Closure
end OAI.NumberTheory.Langlands.LatticeModifications
