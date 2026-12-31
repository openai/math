module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shadow
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Aragon
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SoundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure

/-! Activation for shadow transport and WT coarsening. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

open AG
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure

theorem opal_aragon (R : Roster) [ScanAPI R] (S : Shape R) : Opal.Aragon S := by
  exact Opal.aragon

variable (R : Roster) [Subsingleton R.I] [ReelBase R]

theorem hasShadows : Lamp.HasShadows R := by
  exact Lamp.hasShadows R

theorem opal_full (S : Shape R) : Opal.Full S := by
  exact Opal.full

end Closure

namespace Concrete

scoped instance (priority := 100) afterglow (R : Roster) [R.Valid] [Subsingleton R.I] :
    WTCoarsenAPI R := by
  obtain ⟨_,_,_,_,_,_⟩ := Closure.wt_basis R
  rw [chosenProgram_eq R]
  refine WT.Almanac.Recall.api ?_ (Closure.charged_sound R)
  intro S A B ra rb floor depth all τ fin d vd i j e a x u sign
  rcases sign with ⟨⟨q,h,le⟩,X,r,rfl⟩
  obtain ⟨Y,s,back⟩ := Lamp.recall_offer (Ordnance.Sharpens.allOne floor depth all)
    ra.body rb.body vd le r
  exact ⟨_, ⟨⟨q,h,floor.trans_le le⟩,Y,s,rfl⟩, back⟩

end Concrete
end OAI.NumberTheory.Langlands.LatticeModifications
