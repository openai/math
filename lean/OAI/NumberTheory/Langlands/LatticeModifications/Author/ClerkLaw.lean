module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry

/-!
# Visible Photos are paid at other layouts; enlargement carries the wage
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

namespace Album

variable [Serre.Available.{0}]

namespace Snap.Photo

variable {a a' : b.Snap} (p₀ : a.Photo) (p₁ : a'.Photo) (y : b.run.years.Layouts)

open Wall

structure Salaried (N : ℕ → ℕ) : Prop where
  fits (X) : p₀.stage.book.ok X → (p₀.salaryDeposit y X).Fits b.run.buttons N
  sends (X) : p₀.stage.book.ok X → (p₀.salaryDeposit y X).Sends (p₀.g.light N)
  pays (n : Seal.Mode) : (p₀.salary y n).Pays (tariff (p₀.g.light N))

structure SalaryLink (J : S.Jog) : Prop where
  offer (m n : Seal.Mode) :
    (p₀.salary y m).Offers (p₀.compare p₁ J) (p₀.g.extendTo p₁.g) (p₁.salary y n)
      (((b.run.years.resize y).stage U).cast n p₀.g a.m p₁.g a'.m)

end Snap.Photo

variable (b)

structure Clerk (border : Legend.Patch l) : Prop where
  salaried {a : b.Snap} {p : a.Photo} {N y} :
    p.Visible border N →
    (b.run.years.resize y).Grown U b.run.buttons N p.g a.m →
    p.Salaried y N
  link {a a' : b.Snap} {p : a.Photo} {q : a'.Photo} {N y J r} :
    p.Visible border N → q.Visible border N →
    (b.run.years.resize y).Grown U b.run.buttons N p.g a.m →
    (b.run.years.resize y).Grown U b.run.buttons N q.g a'.m →
    p.Neighbor q J → Theme.Records.Augment U p.g a.m q.g a'.m r →
    p.SalaryLink q y J
  carries {a : b.Snap} {p : a.Photo} {N y y'} :
    p.Visible border N →
    b.run.years.Enlarges U y y' b.run.buttons N p.g a.m →
    ∀ c, (p.salary y c).Carries (p.salary y' c) (b.run.years.enlarge U y y' c p.g a.m) 1

end Album

class ClerkLaw : Prop where
  clerk {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {b : Album x U}
    [Serre.Available.{0}] {border : Legend.Patch l} :
    b.Folio border → b.Clerk border

alias Album.Folio.clerk := ClerkLaw.clerk

end OAI.NumberTheory.Langlands.LatticeModifications.Author
