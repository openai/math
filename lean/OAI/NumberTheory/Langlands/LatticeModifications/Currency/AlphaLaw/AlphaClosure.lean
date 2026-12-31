module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.AlphaAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Follow
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.ChainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI.PlateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-!
# Closure of sparse anchors
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

set_option backward.isDefEq.lazyProjDelta false

theorem AlphaLaw.proved : AlphaLaw := by
  have := Alpha.provedChainLaw.{0}
  have := Pair.GridAPI.proved
  have := sealLaw
  have := DayLaw.proved
  exact {
    continues h u y _ a := by
      refine Alpha.follow h.nightX.routes u.isOpen (h.nightX.movie u.finder).toPerspective
        u.mount u.lens y.isOpen y.mount y.lens (h.playsX u y) ?_ a
      refine Alpha.direct h.dayY.routes y.isOpen (h.dayY.movie y.finder).toPerspective
        y.mount y.lens (fun z hz => ?_)
      obtain ⟨_, age, _⟩ := h.ready.age
      exact ((age.lights .direct).ready.complete _ hz).direct h.up
    finite h u :=
      Alpha.small h.nightX.routes u.isOpen (h.nightX.movie u.finder).toPerspective u.mount u.lens
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
