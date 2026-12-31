module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse

/-!
# Seating through a narrower venue
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory

namespace Scene

variable {ι κ : Type} {L : Lab ι} {M N : Lab κ}
    (A : Scene L) (m : Seal.Mode)
    (V : Lab.Venue M) (W : Lab.Venue N) (p : Lab.Route ι κ)
    (g : A.seed.Rep V.C.Obj) (g' : A.seed.Rep W.C.Obj) (F : V.C ⟶ W.C)

/-- We can use venue V instead of W as far as sales and representatives.
Ratio one. -/
structure Seat : Prop where
  sold : A.SoldAt m V p g 1
  ships (Y) : ∃ X, VenueHelp.Ships V L p X Y
  insert {f X Y} : A.Ticket m V p g 1 f → VenueHelp.Ships V L p X (f.obj Y) →
    ∃ f', A.Ticket m W p g' 1 f' ∧ VenueHelp.Ships W L p (F.obj ∘ X) (f'.obj Y)

variable {U : Studio κ} {Y : Mint U.heart}

/-- On selling via seeds into a studio, one can use the stage on M
*through* the expanded seal (by the entry map). -/
abbrev SeatThrough (E : U.Expanse Y) (i : A.seed.Map U.seed) (k : Seal.Mode) (M : Lab κ) :=
  A.Seat m ((U.stage M).sec k) (E.venue k) p
    (((U.stage M).gen k).pre i) ((E.gen k).pre (i.comp E.incl))
    (E.enter k M k)

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
