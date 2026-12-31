module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Counts
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw

/-!
# Era rent payments

Like Persona's late invoicing at the calendar layout,
now an invoice can name its payout at every approved kit.
We use Era aperture-independent eligibility and Clerk's
salary on the same deposit at the resized venue.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands
open Lander Author Mandate BoxOffice
open scoped Ac
open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ArithmeticShtukas.Mountain

-- For the kit validity check we keep dependencies low.
private lemma valid {S : Store} (r : S.Routes) {k : Kit} (h : k.Fits) :
    (k.layout r.place).Valid := by
  unfold Kit.layout
  rw [Room.eval_eq _ r.union, Room.eval_eq _ r.union]
  exact ⟨⟨r.bank h.seed.nonempty, r.bank h.test.nonempty, r.disjoint h.disjoint,
      by rw [← r.union, ← r.compl]; exact r.bank h.room⟩,
    h.rolesSeed, h.rolesTest, h.roles_disjoint, h.roles_room⟩

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}]
  {a : Persona b y} {H : Head a.site} {d : Bool}

structure Rentable (a : Persona b y) (H : Head a.site) (d : Bool)
    (r : b.run.years.Layouts) : Prop where
  salaried : (a.photo H d).Salaried r (fun _ => S.clock.totalDim)
  lights : ((b.run.years.resize r).stage U).Lights .direct (a.site.side d) a.m

theorem Opening.rentable
    [LocalCore C] [SemTensor C] [TailTensor C]
    [DayLaw] [ClerkLaw] {B : Board}
    (h : a.Opening B) (g : H.Good B.c) (d : Bool) (r : b.run.years.Streets)
    {k : Kit} (hk : k.Fits) :
    a.Rentable H d (rentalLayout r k) := by
  have := h.agency.estate
  have v := h.visible h.ci h.enlisted.warm rfl (g.lit h.good) d
  have age := (h.ages d).resize (rentalLayout r k) (.of_forall fun i => valid (r i) hk)
  exact ⟨h.enlisted.folio.clerk.salaried v ⟨_, age⟩, age.lights _⟩

open AG AG.Space
variable [HaveLocale]
  [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
  [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
  [TileOrientation p l.ground.k S.n S.Emb]
  {r : b.run.years.Streets} {k : Kit}
  (h : a.Rentable H d (rentalLayout r k))
  {f : (shape H).Flare} {X : H.D.Rig} {w : l.Weight}

include h

theorem Rentable.counts [BookLaw] [SealLaw]
    {p : H.Invoice d X}
    (owed : Owed H d (creator f) (l.maproll w) p) :
    a.Counts H d X (rentalLayout r k) p (a.rent H f d r k w) := by
  intro θ t Z
  exact Ordnance.ChartBook.Stand.late_price
    (h.salaried.pays _)
    (fun {_} x => ((h.salaried.sends _ x.ok).valid _))
    h.lights.ready h.lights.staffed
    ⟨H.ok d X, (h.salaried.fits X (H.ok d X)).healthy⟩
    t owed.eligible (fun _ => owed.redeem) Z

theorem Rentable.countsSlip {m c n b' u t} {g : Slip H.D.A (dial H d) X}
    (pay : Honors m c n b' u (price H d (creator f)) t g)
    (mint : l.maproll w = t.weight) :
    a.CountsSlip H d X (rentalLayout r k) g.s (a.rent H f d r k w) := by
  unfold CountsSlip rent
  rw [mint]
  exact funext (Honors.salary pay (h.salaried.pays _) h.lights.staffed)

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
