module

public import OAI.NumberTheory.Langlands.LatticeModifications.SalvageLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Lights

/-!
# Reminting at width limits

For each row choose the coefficient category on which to use
the tester (choose a Mint). Write Y for the family of choices.
The resulting pack of payments is `pays`; it retains the paid
quiver (`invoice`). For the master it is the original pack.

`Lease.encore` (in `Lease.EncoreClose`) gets credentials for any such family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {border : Legend.Patch l}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    (r : Spool x U V) (p₀ : a.Photo)

abbrev depot (z) (j : J) :
    Teller.Deposit (a.m.station U p₀.g) ((r.frame j).run.month a.m) (p₀.counter z) :=
  (r.shot p₀ j).deposit z

def Fits (z) :=
  ∀ᶠ j in V.f, (r.depot p₀ z j).Fits (r.frame j).run.buttons r.grade

abbrev Mints (z) :=
  ∀ j : J, Mint (r.depot p₀ z j).berth.B.reader.heart

def GoodMetal (z) (Y : r.Mints p₀ z) :=
  ∀ᶠ j in V.f, (Y j).Good 1

abbrev master (z) : r.Mints p₀ z :=
  fun j => (r.depot p₀ z j).berth.mint

theorem goodMetal_master [MintLaw] (z) :
    r.GoodMetal p₀ z (r.master p₀ z) :=
  .of_forall fun _ => (Heart.master _).toGood

abbrev pays (z) (Y : r.Mints p₀ z) : r.Pack p₀ z :=
  fun j => ((r.depot p₀ z j).invoice (Y j)).pay

theorem pays_master (z) :
    r.pays p₀ z (r.master p₀ z) = r.pile p₀ z :=
  funext fun j => (r.depot p₀ z j).master_pay

structure Encore (z) (Y : r.Mints p₀ z) : Prop where
  certified : ∀ᶠ j in V.f, (r.depot p₀ z j).Certified (Y j) (p₀.g.light r.grade)
  replays : r.Replays p₀ z (r.pays p₀ z Y)
  encore (c) : (r.board p₀ z (r.pays p₀ z Y) c).Encore
    (fun j => (r.depot p₀ z j).door)
    (fun j => ((r.depot p₀ z j).invoice (Y j)).row)
    (r.scan p₀.g a c) (p₀.g.light r.grade)
    ((r.clipper p₀.g a).forget p₀.g.plainHead.eff)
    ((r.clipper p₀.g a).lift p₀.g.plainHead.eff)

variable [LocalCore C] [SemTensor C] [TailTensor C]
    {r p₀}

omit [Serre.Available] in
theorem Turning.fit_depots [Custodian.Period.TillKit] (h : r.Turning border)
    (hp : p₀.Admitted border) {z} (ok : p₀.stage.book.ok z) :
    r.Fits p₀ z := by
  filter_upwards [h.frames] with j hn
  have ap := hp.reshoot (r.frame j)
  exact (hn.folio.registered (ap.session hn.toRange) ok h.inner
    ⟨_, hn.age_at ap⟩ rfl).fits

theorem Lease.encore_of_certified [BookLaw] [Price.InitialAPI] [SealLaw]
    (h : r.Lease border) (hp : p₀.Admitted border) {z} (ok : p₀.stage.book.ok z)
    {Y : r.Mints p₀ z}
    (v : ∀ᶠ j in V.f, (r.depot p₀ z j).Certified (Y j) (p₀.g.light r.grade)) :
    r.Encore p₀ z Y := by
  have w : r.Replays p₀ z (r.pays p₀ z Y) := v.mono fun _ t => t.replay
  refine ⟨v,w,fun c => ?_⟩
  have a := h.archive hp c
  exact (a.recovered ok w).encore
    (v.mono fun _ t => (t.receipt c).ready)
    (v.mono fun _ t => t.seed)
    a.record.dense

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
