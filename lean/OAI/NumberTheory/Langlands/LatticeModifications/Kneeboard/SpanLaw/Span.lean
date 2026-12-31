module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Gantry
public import OAI.NumberTheory.Langlands.Calibration.SwayAPI

/-!
# Kneeboard interface: negative tails from session
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open _root_.CategoryTheory DG Calibration Collapse

class SpanLaw : Prop where
  sways {C D : DGCat.{0}} [Stable C] [Stable D] {E : Type} [AddCommMonoid E]
    {P : Price C.triCat} {Q : Price D.triCat}
    {L : C ⟶ D} {m : E → Mark D} {e f : E} {a b : Mark C}
    {A : Ac.{0}} [Tensor A] {S : ActionA C.triCat.ac A} :
    Gantry P Q L m e f a b → Session S a b →
    Sways S P (recess L m e) (recess L m f) 8

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
