module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting

/-!
# Annual periods with fixed climate

`Album`: a common year-run (lamp widths and physical parameters).

`Snap`: a single record shooting with fixed climate, tray override as
needed.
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

abbrev background (P : Plate l E s) (W : ℝ) (e : I → ℝ) : Run E (s.theme I) where
  actor := P.actors I
  win _ := P.win
  d _ := W
  e := e

structure Album (x : Tape P D) (U : UFrame I) where
  H : Fleet R p
  W : ℝ
  e : I → ℝ
  lit : (background P W e).Lit

namespace Album

variable (b : Album x U)

abbrev run := background P b.W b.e

open Classical in
/-- Common width shift (pointwise t, acts only needed in years with ground). -/
def beam (t : ℝ) : b.run.Coin :=
  if h : b.run.Ground then (h.acts (fun _ => t)).choose else fun _ => 0

structure Snap (b : Album x U) where
  y : ℕ → S.QuakeShape
  t : Terrain l y
  d : Deck U
  m : (s.theme I).Records
  flap : I → Option Tray := fun i => some (d.tray i)

namespace Snap

variable {b} (a : b.Snap)

@[instance_reducible]
def shooting : Shooting x U a.y where
  d := a.d
  m := a.m
  T _ := a.t
  W := b.W
  e := b.e
  flap := a.flap

abbrev station (g : Face) := a.m.station U g
abbrev paid := b.run.paid a.m
abbrev holder := b.run.holder a.m
abbrev sun (t : ℝ) := b.run.sun a.m (b.beam t)

variable {σ : Type} {Z : Finset ℕ}

@[instance_reducible]
def period (g : Face) (G : Legend l a.y Z σ) : Custodian.Period (a.station g) a.holder G.O :=
  a.shooting.period b.H g G a.t b.lit

structure Clear (f : Face) : Prop where
  fits : Terrain.Fits f a.t
  booked : a.shooting.Booked f

end Snap
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
