module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet

/-!
# Horizontal wage credentials

The unary setter prices and commutes with fee tickets under enlargements of
actual records/palette and jogs of terrain.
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

open Wall
variable (p₀ : a.Photo) (p₁ : a'.Photo)

/-- Relation of calls for a jog. -/
def compare (J : S.Jog) (u : p₀.B.A.Call) (v : p₁.B.A.Call) :=
  ∃ z z', J.Rel z z' ∧ u = p₀.B.call z ∧ v = p₁.B.call z'

variable [Serre.Available.{0}]

structure Page (N : ℕ → ℕ) : Prop extends p₀.Report N where
  pays (n : Seal.Mode) : (p₀.bounty n).Pays (tariff (p₀.g.light N))

structure Link (J : S.Jog) : Prop where
  offer (m n : Seal.Mode) :
    (p₀.bounty m).Offers (p₀.compare p₁ J) (p₀.g.extendTo p₁.g) (p₁.bounty n)
      ((b.run.years.stage U).cast n p₀.g a.m p₁.g a'.m)

end Snap.Photo

variable (b)
structure Ink (border : Legend.Patch l) [Serre.Available.{0}] : Prop where
  page {a : b.Snap} {p : a.Photo} {N} : p.Visible border N → p.Page N
  link {a a' : b.Snap} {p : a.Photo} {q : a'.Photo} {N J r} :
    p.Visible border N → q.Visible border N →
    p.Neighbor q J → Theme.Records.Augment U p.g a.m q.g a'.m r →
    p.Link q J

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
