module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Bottle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Axle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Spoke.Trundle
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Spark

/-! # Source and payment together -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


namespace Hub.Cask
open LongBridge
variable [Serre.Available.{0}]
variable {H : Hedge M} {g : Gear d} {o : Office M (active x y j).P.Yaw}
variable {A : Mint (till (baseClock x y j) o.lamp)} (h : Hub w x y c j H g (o.reader (baseClock x y j)) A)
variable {z : Cellar x y o.lamp} [CastLaw]
variable (m : Cask w x y c j d o z)


@[instance_reducible]
def source : w.Source A (z.base (baseClock x y j)) c j d :=
  (m.wheel h).voucher.source

theorem earns (a b u f) (v : (m.source h).chosen a b u f) :
    (z (packet a)).Earns (z (packet b)) (baseClock x y j) f := by
  rcases v with ⟨_,n⟩|⟨σ,f,k,_,t,_,e,rfl⟩
  · rw [show f = fun _ => 0 from funext n]
    exact earns_zero _ _ _ _ _
  · exact (m.deposit h a b u σ f k
      (h.charge.sound.edge a.s b.s σ u.s.x) t.1 e rfl).1

end Hub.Cask
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
