module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.ReturnLaw.Return

import OAI.NumberTheory.Langlands.LatticeModifications.Test.ReturnProof
import OAI.NumberTheory.Langlands.LatticeModifications.Press
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Closure: return law -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false in
public theorem returnLaw : ReturnLaw := by
  let := DG.roofLaw
  let := Relief.law
  refine ReturningTools.law ⟨fun S => (Relief.qff S S.T).full,
    fun S => (Relief.qff S S.T).faithful, ?_⟩
  intro ι S m η
  refine ⟨lin.map2 η ≫ eqToHom (by rw [lin.map_id, Strict.id_enh]), fun a => ?_⟩
  erw [atV_comp, lin.atV_map2, atV_eqToHom]
  exact Category.comp_id _

end OAI.NumberTheory.Langlands.LatticeModifications.Test
