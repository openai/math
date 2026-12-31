module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Cask
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Mercy
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Pint

/-! # The crate tap -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


open LongBridge Fissure Supply
variable [Serre.Available.{0}]

@[expose] def rev : Peak.Side → Bool
  | .X => false
  | .Y => true

theorem tap
    (a : TripLog w x y c j d)
    {s : PIT.Station I} {slots : Finset ℕ} {p : Lamps M} {q : Qty}
    {v z : Vault p}
    (g : Stock s p slots)
    (r : Crossing s q slots (bareSheet a).box (staticSlot a.s).box (rev j))
    (m : ∀ k, Mercy s q slots (z k) (v k))
    (l : Receipts.Valid s.U (Office.forms M (localSheet a).box))
    (f : Wealth M) :
    Flint v z s.U (crate a) := by
  cases j
  · exact pint g r (redeemsX w.left.batch (bud a.s) (live a).val.box _ _) m l
      (r.swarm.forms f)
  · exact pint g r (redeemsY w.right.batch (bud a.s) (live a).val.box _ _) m l
      (r.swarm.forms f)

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
