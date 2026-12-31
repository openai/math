module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Kick

/-! # Kiosk motion into an active grove -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}

variable (w x y c j)

structure Charge (H : Hedge M) (g : Gear d) : Prop where
  clock : w.hedge.st.U = H.st.U
  region : ∀ᶠ i in H.st.U.f, w.hedge.region i ≤ H.region i
  hinge : Shuttle.Hinged w.hedge w.viewer
  ok : g.OK H.st.U
  openG : H.guard = Guard.any M
  grown (a : Bay w x y c j d) : H.Grown (lotGrain a)

variable {w x y c j} {H : Hedge M} {g : Gear d}

@[instance_reducible]
def Charge.kick (h : Charge w x y c j H g) :
    Kick w.hedge (w.rack x y c j d).x.d H.grove where
  obj a := ⟨lotGrain a,h.grown a⟩
  map a b f u := relay a b f (g.move u)

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
