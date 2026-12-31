module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Arena
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Siting.Ticket

/-!
# Getting a worksheet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

open Moray Wall Filigree AG AG.Space

variable [Serre.Available.{0}]
  {D : Daylight S} {r : Reservoir} {c : Census} (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  {ι : Type} {Q : (s.g.shape s.g.base).Center}
  (t : ι → Locker.Request Q)
  (v : ι → S.FanMap)
  (disj : Pairwise fun i j => Disjoint ((v i).coin s.P.l) ((v j).coin s.P.l))
  (fuel : Moray.Fuel D r c s.P.out s.P.l)
  {K : Set S.clock.Color} {f : Face} (cov : Cove s.g K s.P.t f s.j)

include disj fuel cov

lemma sheet_of_stock {p : ∀ i, (t i).Package} {Y : ι → Set (Root s.g)}
    (stock : ∀ i, TraceCharge.Stock r s (t i) (p i) (Y i)) :
    ∃ o, TraceCharge.Sheet D r s f K p Y v o := by
  have gate (i) : ((t i).salon (p i) (Y i)).pantry.Gate r K s.P.t f s.j :=
    ⟨cov, (stock i).salon.valid⟩
  choose o ho using fun i => (gate i).serve fuel (v i)
  exact ⟨o, stock, ho, disj⟩

lemma sheet (arm : Locker.Armoire s.g r) (valid : ∀ i, (t i).Valid) :
    ∃ p : ∀ i, (t i).Package, ∃ Y o, TraceCharge.Sheet D r s f K p Y v o := by
  choose p hp redeem using fun i => s.stockOption arm (t i) (valid i)
  choose Y hY using hp
  exact ⟨p, Y, sheet_of_stock s t v disj fuel cov (fun i => redeem i _ (hY i))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip
