module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Flue

/-!
# Openings and workshops supporting Era cruise
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Emission Costume Kiln
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

class GearUpKit : Prop where
  equipped {K : Ac.{0}} [Tensor K] {E : Costumer K}
      {I : Type} {T : Theme I} {x : Yearly E T} :
    E.On → (∀ i, (x i).Ready) →
    ∀ v U, (x.years v).Equipped U (x.buttons v)
  yawns {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {x : Costume E s} :
    E.On → x.Ready → ∀ v m, m.Sound → (x.year v).Open m (x.buttons v)

structure ShopFloor (x : Costume E s) (v : x.View) : Prop where
  market : (x.socket v).palet.Market
  rings : Rings (x.socket v).palet
  workshop : (x.socket v).palet.counter.Workshop

class ShopFloorKit : Prop where
  floor {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {x : Costume E s} :
    E.On → x.Ready → ∀ v, ShopFloor x v

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
