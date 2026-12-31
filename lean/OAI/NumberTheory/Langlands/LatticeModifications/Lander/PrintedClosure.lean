module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.WeaveWriteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# PrintedKit closure
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open Supply

attribute [local instance]
  weaveWriteLaw
  Dust.chartKit

theorem printedKit : PrintedKit := by
  exact {
    written := fun r m h =>
      let v := (r.valid m h).signed
      WeaveWriteLaw.written h.names v (r.flat m h)
        (Book.grade_spec (Dust.ChartKit.weaveBook h.names v)).2 }

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
