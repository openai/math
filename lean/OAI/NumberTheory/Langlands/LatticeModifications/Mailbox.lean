module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Photo
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Hours

/-!
# Deploying albums with their actual support

Fix a `Mailbox` for the tape (provided upstream by day certification).
This tracks each width-qualified album and its support properties
`Enlisted`. This is before any choices of years, payrolls, admission
or models.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

  {border : Legend.Patch l}

namespace Author.Album

structure Support (b : Album x U) (border : Legend.Patch l) : Prop where
  ground : b.run.Ground
  stocked : b.run.years.Equipped U b.run.buttons
  folio : b.Folio border

end Author.Album

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Lander.Tape

structure Mailbox (x : Tape P D) (H : Fleet R p) (border : Legend.Patch l) : Prop
    extends x.Slot H where
  warm : P.Warm (H.ore S)
  licenses : ∃ dimmer, x.Licenses H border dimmer
  support {I : Type} {U : UFrame I} (v : Hours U) :
    (toSlot.album v).Support border

end Lander.Tape

variable {b : Album x U}

namespace Author.Album

structure Enlisted (b : Album x U) (border : Legend.Patch l) : Prop
    extends x.Mailbox b.H border, b.Range, b.Support border

namespace Enlisted

theorem stocks (h : b.Enlisted border) : b.run.years.Stocks U b.run.buttons :=
  h.stocked.stocks

/-- Station Age at any covered face with a usable snapshot.
No payroll photographs needed at this stage. -/
theorem age (h : b.Enlisted border)
    {a : b.Snap} {f g : Face} (ha : a.InFocus f) (hg : g.Nonempty) (cov : a.d.Covers g) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d g a.m :=
  h.toRange.lights h.warm ha.fits ha.under ha.ok hg cov

end Enlisted
end Author.Album

namespace Lander.Tape.Mailbox

/-- Given album presentation of a width-qualified case. -/
theorem enlisted (h : x.Mailbox b.H border) (r : b.Range) : b.Enlisted border :=
  ⟨h, r, h.support (b.hours r)⟩

/-- Given raw hours presentation of a width-qualified case. -/
theorem roster (h : x.Mailbox H border) (v : Hours U) :
    (h.album v).Enlisted border :=
  enlisted h (h.range v)

end Lander.Tape.Mailbox
end OAI.NumberTheory.Langlands.LatticeModifications
