module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundKit.Ground
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundProof
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.EpisodeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LumenClosure
import OAI.CategoryTheory.Langlands.DenseClosure

/-!
# GroundKit closure
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open _root_.OAI.CategoryTheory

attribute [local instance]
  Custodian.sleeveKit
  PIT.lumenKit
  Langlands.actionRealization

theorem groundKit : GroundKit := by
  exact groundProof

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
