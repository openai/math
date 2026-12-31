module

public import OAI.NumberTheory.Langlands.Law.Pivot.API
import OAI.NumberTheory.Langlands.Law.Pivot.Gain
import OAI.NumberTheory.Langlands.Law.Row.Supply
import OAI.NumberTheory.Langlands.Law.Pivot.Descent
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.Law.ComparisonClosure

public section
namespace OAI.NumberTheory.Langlands.Law.Pivot

variable [Serre.Available.{0}]

instance optimized : API := by
  let := Transverse.approxAPI
  have : Positive := by
    constructor
    intro C A _ _ _ _ _ _ hs F G v r d low pos l
    let u := UFrame.omega
    have s := hs.transport (u.rankedDiag_scales A) zero_lt_one
    obtain ⟨p,h,k⟩ := gain s Row.step_supply _ (Low.step low u) pos l.le
    exact ⟨_,holdsField_step u F G p h,k⟩
  exact proveAPI

end OAI.NumberTheory.Langlands.Law.Pivot
