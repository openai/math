module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound

import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

theorem wt_basis :
    ∃ _ : Good (pt R.k), MarkProper R.p R.k R.n R.E ∧ ReelBase R ∧ R.Valid ∧
    ChowPointAPI R.k ∧ ProperCancel (Space R.k) := by
  have := J.haveValid
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

end Closure
end OAI.NumberTheory.Langlands.LatticeModifications
