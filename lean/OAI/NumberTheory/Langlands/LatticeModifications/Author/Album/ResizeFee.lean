module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.EdgePair
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Width
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry

/-!
# Fee width premium for photographs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap}

abbrev Snap.Photo.resize (q : a.Photo) (b' : Album x U) : (a.resize b').Photo :=
  ⟨q.j,q.g,q.B,q.stage⟩

/-- Resizing carries paid bounties at any common grown layout. -/
class ResizeFeeLaw : Prop where
  carries
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap} {q : a.Photo}
    [Serre.Available.{0}]
    {H H' : Legend.Patch l} {n : ℕ → ℕ} {y : b.run.years.Layouts} :
    P.win.SideLit → b.ExtendsTo b' →
    b.Folio H → b'.Folio H' →
    q.Visible H n → (q.resize b').Visible H' n →
    ((b.pair b').redress y).Both U b.run.buttons n q.g a.m →
    ∀ c, (q.salary y c).Carries ((q.resize b').salary y c)
      (((b.pair b').redress y).widen U c q.g a.m) (b.W / b'.W)

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
