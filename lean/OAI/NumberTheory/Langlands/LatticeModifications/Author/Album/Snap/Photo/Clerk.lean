module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeLow

/-!
# Album wages at other layouts
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U}

namespace Album.Snap.Photo

variable {a : b.Snap} (p₀ : a.Photo) (y : b.run.years.Layouts)

/-- Use the very same deposit across layouts. -/
abbrev salaryDeposit (X) : Teller.Deposit
    (a.m.station U p₀.g)
    ((b.run.years.resize y).wide b.run.wide a.m)
    (p₀.counter X) :=
  p₀.deposit X

variable [Serre.Available.{0}]

abbrev salaryStand : p₀.stage.book.Stand ((b.run.years.resize y).scene U p₀.g a.m) :=
  ⟨fun X => (p₀.salaryDeposit y X).passbook⟩

/-- At the album's own layout this is definitionally `p₀.bounty n`. -/
abbrev salary (n : Seal.Mode) := (p₀.salaryStand y).bounty n

end Album.Snap.Photo

end OAI.NumberTheory.Langlands.LatticeModifications.Author
