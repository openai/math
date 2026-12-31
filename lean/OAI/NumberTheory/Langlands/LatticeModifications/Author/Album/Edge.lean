module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Side
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

/-!
# Changing an album width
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

/-- Common economic data, with locker years identical a.e. -/
structure ExtendsTo (b b' : Album x U) : Prop where
  fleet : b.H = b'.H
  pos : 0 < b.W
  le : b.W ≤ b'.W
  year : b.e =ᶠ[U.f] b'.e

abbrev Snap.resize (a : b.Snap) (b' : Album x U) : b'.Snap :=
  ⟨a.y,a.t,a.d,a.m,a.flap⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
