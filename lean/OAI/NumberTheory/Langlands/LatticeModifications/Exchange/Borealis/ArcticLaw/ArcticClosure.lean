module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Arctic
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub.Camp.WinterPractice
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI.PlateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Party
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-! Closure of Arctic via the two plates. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

set_option backward.isDefEq.lazyProjDelta false

public theorem ArcticLaw.proved : ArcticLaw := by
  let := Pair.GridAPI.proved
  let := Pair.WelcomeAPI.proved
  let := Party.partyAPI.{0,0}
  let := haveCanvasLaw
  refine ⟨fun h => ?_, fun h => h.itinerary.some.forecast⟩
  obtain ⟨k⟩ := h.itinerary
  refine ⟨_, k.course, k.valid, rfl, k.camp.spikes k.alpine, fun δ hδ => ?_⟩
  obtain ⟨ε,pos,tol⟩ := k.tolerance δ hδ
  refine ⟨ε,pos,fun Ω η value dep he => ?_⟩
  obtain ⟨shift,week⟩ := k.crossing dep
  exact ⟨k.collar η shift,k.camp.bin week,tol _ _ he⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
