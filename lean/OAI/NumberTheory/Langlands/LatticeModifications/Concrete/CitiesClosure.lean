module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Allocation
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.AllocationProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.GlowProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BlinkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WarmClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TempleClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Wall Lamp
open scoped AG.Concrete

theorem lampCities (R : Roster) [ReelBase R] [Subsingleton R.I] :
    HomeAPI R ∧ OverAPI R ∧ AllocationLaw R := by
  have : R.Valid := J.haveValid.valid ..
  have := glowAPI R
  have := blinkLaw R
  have := scanAPI R
  have := plateauAPI R
  have : ∀ S : Shape R, LandAPI S := landAPI
  exact ⟨homeAPI, overAPI, allocationLaw R⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
