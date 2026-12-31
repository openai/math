module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Cask.Vintage
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth

/-! # Source of a cube receipt -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Cask
open Peak PIT Lab Wall Rees Kiosk LongBridge
open _root_.CategoryTheory DG
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}
variable [Serre.Available.{0}]
variable {H : Hedge M} {g : Gear d} {o : Office M (active x y j).P.Yaw}
variable {A : Mint (till (baseClock x y j) o.lamp)}
variable (h : Hub w x y c j H g (o.reader (baseClock x y j)) A)
variable [CastLaw]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {p : WheelDial (baseClock x y j) o.lamp} {B : Booth Z p x y} {s : ℚ} {Ω : Z}

theorem stampReceipt
    (m : Cask w x y c j d o (fun a => (B.chest a).vault))
    (ox : Oxygen A (B.bourse Ω) s (m.source h))
    (a : TripLog w x y c j d) :
    ∃ n : ((draft ox).app a.s).map ((active x y j).test.atPacket _ a.x).h ≅
        (betaRow (B.bourse Ω) s (packet a)).map A.up,
      n.hom.src =
      ((active x y j).test.atPacket _ a.x).h.map (Iso.refl _).hom ≫
        (h.dot a).hom ≫
          A.up.map ((cellarAt o a).map (B.chest (packet a)).vault (baseClock x y j) (crate a)) := by
  refine ⟨draftReceipt ox a, ?_⟩
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Cask
