module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Rolls.RollLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Swings.SwingLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Turntable.RollSession
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ballroom.SwingSession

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
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harp
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Spindle

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

attribute [local instance]
  chartedAPI scanAPI plateauAPI blinkLaw Mint.eAPI

theorem charged_rolls [ReelBase R] : (WT.charged R).Rolls := by
  have := chowField R.k R.p
  obtain ⟨-,-,-,_,-⟩ := wt_basis R
  exact WT.Turntable.rolls (R := R) (WT.turntable (by intros; infer_instance)) crownAPI (by intros; infer_instance)

theorem charged_swings [ReelBase R] : (WT.charged R).Swings guild := by
  have := chowField R.k R.p
  obtain ⟨-,-,-,_,-⟩ := wt_basis R
  refine WT.Ballroom.swings (R := R) (WT.ballroom landAPI crownAPI ?_ ?_ ?_) ?_
  all_goals intros; infer_instance

end Closure
end OAI.NumberTheory.Langlands.LatticeModifications
