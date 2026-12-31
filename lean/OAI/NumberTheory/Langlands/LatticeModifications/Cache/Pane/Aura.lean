module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stove

/-! A priced reading, and its ray detection test. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Lab Filter

variable {X C : DGCat.{0}} [Stable X] [Stable C] {ι : Type} {U : Test ι}

/-- A ray of hot coupons. -/
def Flint (U : Test ι) (hot : U.Packet → Prop) : Prop :=
  ∃ h : ι → ℚ, U.cone.Pos (qr h) ∧ ∀ᶠ t : ℚ in atTop,
    ∃ x : U.Packet, U.rank x = 1 ∧ U.label x = t • h ∧ hot x

structure Aura (P : Price X.triCat) (H : Price C.triCat) (a : Enh X (U.Rep C))
    (hot : U.Packet → Prop) : Prop where
  dc : P.DirectComplete
  complete : H.Complete
  rich : ∃ d, U.Rich d
  flint : Flint U hot
  vertex (i) : P.MapBounded H ((vert _ i).enh.comp a).h
  display : ∃ ok, ∃ z ∈ U.cone.tube,
    let T := (U.venue H ok).P.price z
    P.Display T a.h ∧ T.Complete

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
