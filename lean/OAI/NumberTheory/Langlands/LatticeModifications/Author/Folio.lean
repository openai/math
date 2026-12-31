module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Photo
public import OAI.NumberTheory.Langlands.LatticeModifications.JogCore
public import OAI.NumberTheory.Langlands.LatticeModifications.DeepFill
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Memo
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode

/-! # Year-level economy API -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open CategoryTheory.Langlands

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

structure Backer (b : Album x U) (border : Legend.Patch l)
    (dimmer : Finset ℕ → ℝ → ℝ) (fit : l.Quake → Prop) : Prop where
  licenses : x.Licenses b.H border dimmer
  ready : P.actor.Ready
  echo : D.choir.Echo
  memo : x.Memo
  fill : b.H.DeepFill fit border
  fitted {f y} {t : Terrain l y} : Terrain.Fits f t → ∀ j ∈ f.slots, fit (t.venue.quake j)

class FolioKit : Prop where
  album
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p}
      {I : Type} {U : UFrame I}
      {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
      [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      {D : Vox R p C} {x : Tape P D}
      [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
      {b : Album x U} {border dimmer fit} :
    Backer b border dimmer fit → b.Folio border

end OAI.NumberTheory.Langlands.LatticeModifications.Author
