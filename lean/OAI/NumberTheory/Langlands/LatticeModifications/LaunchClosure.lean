module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SoundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.LaunchProof

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BodyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureArm
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

theorem roomy_apis : PlateauAPI R ∧ ArmAPI R ∧ BodyAPI R := by
  exact ⟨plateauAPI R,armAPI R,bodyAPI R⟩

end Closure
open Closure

/-- Compact charge (chamber finite measurements), at concrete choices. -/
theorem compact_charge (R : Roster) :
    ∃ _ : Good (pt R.k), ∃ _ : MarkProper R.p R.k R.n R.E,
    ∃ _ : ReelBase R,
      R.Valid ∧ ChowPointAPI R.k ∧ ProperCancel (Space R.k) ∧ WT.Launch R := by
  obtain ⟨g,m,b,v,c,p⟩ := wt_basis R
  obtain ⟨_,_,_⟩ := roomy_apis R
  exact ⟨g,m,b,v,c,p,WT.launch (charged_sound R)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
