module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Shared.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till

/-!
# Photo rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap}
    {Z : Finset ℕ} {σ : Type} {g : Face} {G : Legend l a.y Z σ}
    {T : Wall.Roster} {H : Wall.Shape T} {J : Wall.Counter H g} {w : G.O.Prices J}

abbrev Snap.drop (a : b.Snap) (g : Face) (G : Legend l a.y Z σ)
    {J : Wall.Counter H g} (w : G.O.Prices J) :
    Period.Till (a.station g) a.paid a.holder J :=
  ⟨_,_,a.period g G,w,a.sun⟩

class RimLaw : Prop where
  shared
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap}
    {Z : Finset ℕ} {σ : Type} {g : Face} {G : Legend l a.y Z σ}
    {T : Wall.Roster} {H : Wall.Shape T} {J : Wall.Counter H g} {w : G.O.Prices J} :
    P.win.SideOpen → b.ExtendsTo b' →
    (a.drop g G w).Opened → ((a.resize b').drop g G w).Opened →
    (a.drop g G w).deposit.Shared ((a.resize b').drop g G w).deposit (b.W / b'.W)

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
