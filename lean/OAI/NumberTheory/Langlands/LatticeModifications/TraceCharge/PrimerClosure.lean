module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Primer
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Print
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LockerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.GlossaryClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure

/-! # Issuance of the Era primer -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open _root_.Filter Wall Solo
open scoped AG.Concrete Concrete

attribute [local instance] J.allValid

theorem primer [DayKit] :
    ∀ᶠ t in Day.daytime, Primer t.W t.r := by
  filter_upwards [Day.eventually_r Reservoir.wellspring.fits, Day.bazaar]
    with t w baz
  exact {
    action _ := inferInstance
    proper _ := inferInstance
    armoire A _ g := Closure.armoire (baz _ A.l).portrait w g
    edition A _ _ _ _ := edition fun Q => by
      obtain ⟨_,_,h,_⟩ := Closure.glossary Q
      exact h
  }

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
