module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.YearTill
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Forecourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Jog

/-!
# Album photographs and the horizontal economy

A photo is at a single slot. It gives a family of deposits, indexed
by rigs of its chosen model. In session, these synchronize on live
yaws that quote alike throughout a linked pair of terrains.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply Filter Custodian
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

structure Snap.Photo (a : b.Snap) where
  j : ℕ
  g : Face
  B : Forecourt l
  stage : B.Stage g

variable {a a' : b.Snap}

namespace Snap.Photo

open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable (p₀ : a.Photo) (p₁ : a'.Photo)

abbrev legend := p₀.B.P.legend a.y p₀.j

abbrev counter (X) := p₀.stage.book.q X

@[instance_reducible]
def till (X) : Period.Till (a.station p₀.g) (b.run.month a.m) a.holder (p₀.counter X) where
  σ := _
  O := _
  era := a.period p₀.g p₀.legend
  price := p₀.stage.price X
  sun := a.sun

structure Session (border : Legend.Patch l) : Prop where
  active : p₀.stage.Active border a.t p₀.j
  clear : ∃ f, a.Clear f ∧ p₀.g ⊆ f

structure Neighbor (J : S.Jog) : Prop where
  slot : p₀.j = p₁.j
  jog : J.Runs p₀.g a.t a'.t p₀.j
  face : p₀.g ⊆ p₁.g
  sub : a.d ⊆ a'.d
  grows : ∀ᶠ i in U.f, (a'.m i).Enlarges (a.m i)
  marks : Period.UnitBound (a.station p₀.g) (a'.station p₁.g)

def quotePair (X) (c : (p₀.counter X).Yaw) (z : p₀.B.q.Pair) : ℝ :=
  (p₀.B.call z).run X ((p₀.counter X).costs.cost (qr c))

structure Quotes (J : S.Jog) (X Y) (w : PIT.Qty)
    (c : (p₀.counter X).Yaw) (d : (p₁.counter Y).Yaw) : Prop where
  left : (p₀.counter X).ledger.live w c
  right : (p₁.counter Y).ledger.live w d
  matches' (z z') : J.Rel z z' → p₀.quotePair X c z = p₁.quotePair Y d z'

end Snap.Photo

structure Folio (b : Album x U) (border : Legend.Patch l) : Prop where
  opened {a : b.Snap} {p₀ : a.Photo} {X} :
    p₀.Session border → p₀.stage.book.ok X → (p₀.till X).Opened
  registered {a : b.Snap} {p₀ : a.Photo} {X n} :
    p₀.Session border → p₀.stage.book.ok X →
    U.CI → (∃ d, b.run.years.Age U b.run.buttons n d p₀.g a.m) →
    n p₀.j = S.clock.totalDim →
    b.run.Registered (p₀.till X) n
  sync {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo} {X Y J w c d} :
    p₀.Session border → p₁.Session border →
    p₀.stage.book.ok X → p₁.stage.book.ok Y →
    b.run.years.Stocks U b.run.buttons →
    p₀.Neighbor p₁ J → p₀.Quotes p₁ J X Y w c d →
    Teller.Deposit.Sync (M := b.run.years.machine a.m)
      (R := (b.run.years.machine a'.m).R) (p₀.till X).deposit (p₁.till Y).deposit w c d

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author

