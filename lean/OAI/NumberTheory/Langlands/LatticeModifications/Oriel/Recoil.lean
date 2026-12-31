module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reclaim
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skating
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Recoil proof -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open PIT XP

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

theorem recoilProof [DayLaw] : Recoil where
  reissues age _ _ _ _ _ _ _ k w _ _ eq i _ v := by
    have c := ((k.loaded age.polished.toProduction).marked w i).toClear
    exact c.reissue k.slide.covers eq v (congrArg Sheet.box (k.slide.plate w i))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
