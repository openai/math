module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Sail
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Sailing
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Jog closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure

attribute [local instance] haveSwivel' haveKinematics'

public theorem sailKit : SailKit := by
  exact sailing

public theorem jogKit : JogKit := by
  exact sailKit.toJogKit

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure
