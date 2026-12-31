module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase

/-!
# Sealed payment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Lab

namespace Till

variable {σ : Type} {L : Lab σ} {d : Direction L} {A : Scene L}
    (T : Till d) {G : Graph} (x : G.Rep T.home.C.Obj)

/-- Make the actual till the house. Thus over the whole price tube. -/
abbrev room : Scene d.cone := ⟨T.home, G, x⟩

/-- Full sealed issuance for bare-to-paid.
As well as sale into actual sections we ask to have all marks represented
on these sections (`Showcase`); and we record the resulting interpretations
of representatives in the ambient pricing recipe (`Pull`).
-/
structure Receipt (i : A.seed.Map G) (m : Seal.Mode) : Prop where
  ready : (T.room x).Ready
  showcase (n) : T.Showcase ((T.room x).sec n) ((T.room x).see n)
  sold (n) : A.SoldAt m ((T.room x).sec n) d.old (((T.room x).gen n).pre i) 1
  ships {n} (Y) : ∃ X, VenueHelp.Ships ((T.room x).sec n) L d.old X Y
  pull {n F Y X} : A.Ticket m ((T.room x).sec n) d.old (((T.room x).gen n).pre i) 1 F →
    VenueHelp.Ships _ _ _ X (F.obj Y) →
      (⟨T,x.pre i⟩ : A.Passbook d).Pull m Y (((T.room x).see n).obj ∘ X)

end Till
end OAI.NumberTheory.Langlands.LatticeModifications
