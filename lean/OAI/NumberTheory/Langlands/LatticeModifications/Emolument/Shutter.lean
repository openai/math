module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Wages
public import OAI.NumberTheory.Langlands.LatticeModifications.HatchJacket

/-!
# Shutter

A shutter is an album photograph and a rig; wages are assessed
at qualified shutters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open Filter

open Author

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {b : Album x U} {a : b.Snap}

/-- Watch the film develops on the actual calendar. -/
@[implicit_reducible] def watch (z : a.Photo) : Vigil x U a.y where
  a := a.shooting
  H := b.H
  g := z.g
  Z := {z.j}
  σ := _
  G := z.legend
  t := a.t
  lit := b.lit

abbrev yFee (z : a.Photo) (X) (c : (z.counter X).Yaw) : (watch z).Fee :=
  (z.till X).fee c

variable [LocalCore C] [SemTensor C] [TailTensor C]

structure Qualified (patch : Legend.Patch l) (z : a.Photo) (X) : Prop where
  enlisted : b.Enlisted patch
  admitted : z.Admitted patch
  ok : z.stage.book.ok X

/-- Concrete earning observations at the shutter. -/
structure Hired (patch : Legend.Patch l) (z : a.Photo) (X) : Prop where
  wages : ∃ dimmer f, a.shooting.Booked f ∧
    a.shooting.Wages b.H patch dimmer f ∧
    a.shooting.Paletted patch f z.g z.legend a.t
  authorized : (watch z).Authorized
  slots : z.g.slots = {z.j}
  quake : a.t.venue.quake z.j = z.B.q
  price {Z} (mem : z.j ∈ Z) (c) (w : a.t.venue.Pose Z) :
    yFee z X c (z.legend.loc w) = z.quotePair X c (quake ▸ w.pair ⟨_,mem⟩)
  valid {u c} : (z.counter X).ledger.live u c → z.legend.O.Valid (yFee z X c)
  bounded {r} : z.legend.O.Valid r → ∃ h, (watch z).Bounded h r
  ci : U.CI

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
