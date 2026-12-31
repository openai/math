module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Link
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Crop
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.FanProof
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Bellows

/-! # Ex supply -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture

open Supply

attribute [local instance]
  Price.initialAPI_closed
  Lab.BookLaw.proved
  haveCanvasLaw
  haveCastLaw
  haveEdenLaw
  PIT.Forge.DialLaw.proved
  PIT.Forge.wheelLaw
  PIT.gridLaw
  PIT.openWater
  DayLaw.proved
  XP.haveService

public theorem supply [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K]
    {T : Theme I} (e : Fixture K T) {p s d} (h : e.Funds p s d)
    (t : e.u.H.Patch e.q) :
    e.Credential ∧ e.Linked ∧ e.FanReady s :=
  ⟨e.credential_of_green h t (XP.feeGreen h.backed e.c),
    e.linked_of_funds h, prepareFan h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture
