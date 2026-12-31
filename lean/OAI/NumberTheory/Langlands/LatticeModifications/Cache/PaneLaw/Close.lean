module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Wrap
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Budget
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fest
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market.Horizon
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.LuminaLaw.CloseLumina
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProofClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.TuningLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.BellLaw

/-! Closure of positive static station law. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

attribute [local instance]
  DayLaw.proved haveCastLaw haveCanvasLaw LuminaLaw.proved Shuttle.ticketLaw Test.operatorLaw
  stoveLaw DG.roofLaw Fanfare.TuningLaw.proved Fanfare.BellLaw.proved

public theorem PaneLaw.proved : PaneLaw := by
  exact ⟨fun k f => k.budget f, fun k f => Pane.fest
    (k.weather f (k.budget f) k.valid.gx.choose_spec.prod k.valid.gy.choose_spec.prod)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache

