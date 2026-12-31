module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Photo
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Landlord
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Purse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore

/-!
# Fixing the lease terms

At actual Persona, both tenants should have a common landlord.
This means: as plans for layouts vary, still the tenant
fee (on mint weights) is literally rent at the agreed head,
i.e. possession at this plan's resized payment station.
No coupons or appointments needed to specify this criterion;
we later use it when issuing actual appointments.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona
open Lander Author Mandate BoxOffice
open scoped Ac
open ArithmeticShtukas.Mountain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}]

/-- The layout at a kit. -/
abbrev rentalLayout {T : Theme I} {x' : Emission.Years K T} (r : x'.Streets)
    (k : Kit) : x'.Layouts :=
  fun i => k.layout (r i).place

variable (a : Persona b y)

/-- Posted fees at all plans (here the plan
is a workspace kit; the valid plans will be those that Fit). -/
abbrev Tenant (d : Bool) (r : b.run.years.Streets) :=
  ∀ k : Kit, l.Weight →
    ((b.run.years.resize (rentalLayout r k)).venue U .direct (a.site.side d) a.m).C.Obj → ℂ

open Wall AG AG.Space
variable [HaveLocale]
  [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
  [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
  [TileOrientation p l.ground.k S.n S.Emb]

/-- Possession at the resized venue. -/
abbrev rent (H : Head a.site) (f : (shape H).Flare) (d : Bool)
    (r : b.run.years.Streets) : a.Tenant d r :=
  fun k w =>
    (creator f).salary (A := H.D.A) (d := dial H d)
      ((a.photo H d).salary (rentalLayout r k) .direct) (l.maproll w)

/-- Two fee schedules are served by a single head and market. -/
def Tenancy (B : Board) (r : b.run.years.Streets)
    (X : a.Tenant false r) (Y : a.Tenant true r) : Prop :=
  ∃ (H : Head a.site), ∃ f c, H.Enough B.c B.g.min ∧ Landlord H f c ∧
    (∀ k : Kit, k.Fits → ∀ w, l.Mint w → a.rent H f false r k w = X k w) ∧
    (∀ k : Kit, k.Fits → ∀ w, l.Mint w → a.rent H f true r k w = Y k w)

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
