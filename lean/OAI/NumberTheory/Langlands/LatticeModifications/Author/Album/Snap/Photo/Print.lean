module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Photo

/-!
# Unary model wages

In the actual Annual setting we charge at a photograph. The application to
WT pricing takes the photograph at a pose. Every price claim (rig) has a
designated script. The wage of the script uses the unary payment register of
the actual deposit: it is a charge on the bare stage, not merely a number.
-/

@[expose] public section
noncomputable section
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
  {D : Vox R p C} {x : Tape P D}

namespace Album

variable {b : Album x U}

variable {a a' : b.Snap}

namespace Snap.Photo

variable (p₀ : a.Photo)

structure Visible (border : Legend.Patch l) (N : ℕ → ℕ) : Prop where
  session : p₀.Session border
  ci : U.CI
  age : ∃ d, b.run.years.Age U b.run.buttons N d p₀.g a.m
  dim : N p₀.j = S.clock.totalDim

abbrev deposit (X) := (p₀.till X).deposit

variable [Serre.Available.{0}]

abbrev passbook (X) := (p₀.deposit X).passbook

abbrev stand : p₀.stage.book.Stand (b.run.years.scene U p₀.g a.m) :=
  ⟨p₀.passbook⟩

abbrev bounty (n : Seal.Mode) := p₀.stand.bounty n

structure Report (N : ℕ → ℕ) : Prop where
  fits (X) : p₀.stage.book.ok X → (p₀.deposit X).Fits b.run.buttons N
  sends (X) : p₀.stage.book.ok X → (p₀.deposit X).Sends (p₀.g.light N)

variable [Period.TillKit] [Teller.AngleLaw]

variable {p₀} {border : Legend.Patch l} {N : ℕ → ℕ}

theorem Visible.report (h : p₀.Visible border N) (w : b.Folio border) :
    p₀.Report N where
  fits _ ok := (w.registered h.session ok h.ci h.age h.dim).fits
  sends _ ok := (w.registered h.session ok h.ci h.age h.dim).fits.sends

end Snap.Photo
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
