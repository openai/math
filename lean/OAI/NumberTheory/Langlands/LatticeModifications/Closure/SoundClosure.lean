module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Room

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WarmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

theorem charged_sound [ReelBase R] : (WT.charged R).Sound := by
  have := chowField R.k R.p
  obtain ⟨_,_,-,_,_,_⟩ := wt_basis R
  exact WT.sound crownAPI (by intros; infer_instance)

end Closure
end OAI.NumberTheory.Langlands.LatticeModifications
