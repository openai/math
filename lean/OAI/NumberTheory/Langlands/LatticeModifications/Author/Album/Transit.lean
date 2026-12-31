module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Fly
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
import OAI.NumberTheory.Langlands.LatticeModifications.Rebook
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints

/-!
# Ticketed transit to a larger palette (across a crossable jog)

At a unary Year. An earlier bare pose reads horizontal widths on f,
while the receiving pose has more colors g, same-slot(s). Both poses
are **given**, with own arithmetic data; even receiving records need
not be controlled. We want the payment comparison on joint quote legs
into the **larger** book, e.g. a wall. (It is not enough merely to
first use a cobbled-together arithmetic realization of the small
Book and then know how to do immersions of poses that cover large g.)

There is a bridge *to* the receiving pose operated on f. After
that, use the actual ticket sale up to g. The composition gives a
complete comparison of payments for compatible stages, with lift to
the deferred venue. This is useful for arithmetic determinations
where a recipe via an actual joint object is wanted in collapse limits,
including polynomial coefficients (on glossed scripts, staged lifts,
no interchange of limits; cf. Purchase).

API around `Transit`. `Enlisted.transit` produces one.
Read the relation of fares as a passport; read the relation of payments
as a duet ('Delivers', with last-center wages deferred along a ticket).
This is a comparison into arbitrary book stages on right provided
colors are put on a worthy table; left unrestricted stage.
Credential for any actual payment agreement is as in Fly:
common quote scripts and legs.

In detail:

* `Transit` outputs a ticket sale and simultaneous transfer via the
  given bridge; `Transit.ticket_passport`, `ticket_delivers`
  specialize to any such ticket.
* If receiving venue admits entry at f, also for actual entry:
  `Transit.passport`, `Transit.delivers`.

-/


@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {y y' : ℕ → S.QuakeShape}
  {f g : Face} {j : ℕ} {J : S.Jog} {r : ℝ}

namespace Author.Album
open _root_.CategoryTheory DG Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable [Serre.Available.{0}] {c : Seal.Mode}

namespace Snap

/-- Movement grows the palette after the cross. On right use stages
from any worthy table to call in payments. -/
def Transmits (border : Legend.Patch l) (f g : Face) (j : ℕ) (J : S.Jog)
    (a a' : b.Snap) (c : Seal.Mode)
    (Link : ((a'.terminal g c).C.Obj → ℂ) → ((a.terminal f c).C.Obj → ℂ) → Prop) :=
  ∀ ⦃B : Forecourt l⦄ ⦃O : B.Stage f⦄
    ⦃q : l.Quake⦄ ⦃hs : q.SoundWave⦄ ⦃A : Ordnance (q.form hs)⦄ ⦃T : q.Table hs A⦄,
    O.Active border a.t j → T.Worthy border → a'.t.venue.quake j = q →
    ((a.angle j O).bounty c).Duet ((a.angle j O).compare (a'.joint j g T) J)
      (f.extendTo g) ((a'.joint j g T).bounty c) Link

theorem Transmits.imp
    {L L' : ((a'.terminal g c).C.Obj → ℂ) → ((a.terminal f c).C.Obj → ℂ) → Prop}
    (h : Transmits border f g j J a a' c L)
    (hL : ∀ w z, L w z → L' w z) : Transmits border f g j J a a' c L' := by
  intro _ _ _ _ _ _ ox wo eq _ _ _ _ _ i k _ hs
  exact hL _ _ (h ox wo eq i k hs)

abbrev theater (a : b.Snap) (f : Face) :=
  (b.run.years.stage U).scene f a.m

abbrev cast (a : b.Snap) (f g : Face) (c : Seal.Mode) :=
  (b.run.years.stage U).cast c f a.m g a.m

abbrev Ticket (a : b.Snap) (f g : Face) (c : Seal.Mode) :=
  (a.theater f).Ticket c (a.terminal g c) (f.route g) (a.cast f g c)

abbrev Admits (a : b.Snap) (f g : Face) (c : Seal.Mode) :=
  (b.run.years.stage U).Admits c f g a.m

abbrev enter (a : b.Snap) (f g : Face) (c : Seal.Mode) :=
  (b.run.years.stage U).next c f a.m g a.m

/-- Price passport and payment transport along a bridge and ticket sale. -/
structure Transit (border : Legend.Patch l) (f g : Face) (j : ℕ) (J : S.Jog)
    (a a' : b.Snap) (c : Seal.Mode) (r : ℝ)
    (ψ : (a.terminal f c).C ⟶ (a'.terminal f c).C) : Prop where
  bridge : Bridge border f j J a a' c r ψ
  sale : (b.run.years.stage U).Sale c f a'.m g a'.m 1
  sends :
    Transmits border f g j J a a' c fun w z =>
      (a'.terminal g c).Through ((f.route g) f.cone.base) w ∧
      ∃ u, (a'.theater f).Tender c (a'.terminal g c) (f.route g) (a'.cast f g c) w u ∧
        ψ.collect r u = z

namespace Transit

variable {ψ : (a.terminal f c).C ⟶ (a'.terminal f c).C}
    (t : Transit border f g j J a a' c r ψ)

include t

theorem ticket : ∃ θ, a'.Ticket f g c 1 θ := t.sale.soldAt

variable [BookLaw]

theorem ticket_passport {θ} (tk : a'.Ticket f g c 1 θ) :
    (a.terminal f c).Passport ((a'.terminal g c).defer f.cone (f.route g))
      (.id f) r (ψ ≫ θ) := by
  have p := Lab.Venue.Passport.of_shows t.sale.source.staffed.bench
    t.sale.license.staffed.bench (Route.enters_id _) tk.shows
  simpa only [mul_one] using! t.bridge.passport.comp p

variable [SealLaw]

theorem ticket_delivers {θ} (tk : a'.Ticket f g c 1 θ) :
    Transmits border f g j J a a' c fun w z =>
      (ψ ≫ θ).collect r ((a'.terminal g c).late f.cone (f.route g) w) = z := by
  refine t.sends.imp ?_
  rintro w z ⟨thru, u, tender, rfl⟩
  have via := tender.via t.sale.source.ready t.sale.license thru tk
  simpa only [mul_one, via] using! (t.sale.license.late thru).isCharge.collect_comp ψ θ r 1

theorem passport (adm : a'.Admits f g c) :
    (a.terminal f c).Passport (a'.terminal g c) (f.route g) r (ψ ≫ a'.enter f g c) := by
  have p := (Theme.Show.Admission.mk t.sale adm).points
  simpa only [mul_one] using! t.bridge.passport.comp p.toPassport

theorem delivers (adm : a'.Admits f g c) :
    Transmits border f g j J a a' c fun w z =>
      (ψ ≫ a'.enter f g c).collect r w = z := by
  refine t.sends.imp ?_
  rintro w z ⟨thru, u, tender, rfl⟩
  have p := (Theme.Show.Admission.mk t.sale adm).points

  have via : (a'.enter f g c).collect 1 w = u :=
    (p.tender t.sale.source.staffed t.sale.license thru).unique
      t.sale.source.ready t.sale.license thru tender
  simpa only [mul_one, via] using! thru.isCharge.collect_comp ψ (a'.enter f g c) r 1

end Transit
end Snap

namespace Enlisted

open CategoryTheory.Langlands
open Snap Ordnance Ordnance.ChartBook.Bounty

variable [U.CI] [LocalCore C] [SemTensor C] [TailTensor C] [PrintLaw]
    (h : b.Enlisted border)

include h

theorem transit_of_bridge [DayLaw] {ψ} (p : Bridge border f j J a a' c r ψ)
    (l₀ : a'.Lane f) (l₁ : a'.Lane g) (sub : f ⊆ g)
    (slots : f.slots = {j}) (slots' : g.slots = {j}) :
    Transit border f g j J a a' c r ψ := by
  have aug : Theme.Records.Augment U f a'.m g a'.m 1 :=
    .self _ sub (slots.trans slots'.symm)
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨_, fg, _⟩ := l₁.focus
    have af := h.age fg l₀.nonempty l₀.covers
    have ag := h.age fg l₁.nonempty l₁.covers
    exact af.sale c ag aug
  intro B O q hs A T ox wo eq
  have y₀ := wo.active slots l₀.fits.legal eq
  have y₁ := wo.active slots' l₁.fits.legal eq
  have q₀ : (a'.joint j f T).Admitted border := l₀.admitted y₀
  have q₁ : (a'.joint j g T).Admitted border := l₁.admitted y₁
  have off : ((a'.joint j f T).bounty c).Offers Eq (f.extendTo g)
      ((a'.joint j g T).bounty c) (a'.cast f g c) := by
    have lnk := h.link q₀ q₁ (J := .still)
      ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩ (fun _ x => x) aug
    refine Duet.enlarge (lnk.offer c c) ?_
    rintro _ _ ⟨u, v, ⟨_, eq'⟩, rfl, rfl⟩
    exact congrArg _ (eq_of_heq eq')
  intro d X Y x y i k m elig
  refine ⟨((h.page q₁).pays c).through_quote k elig, ?_⟩
  have ok : (T.book f (a'.t.sched.paint f)).ok Y := by
    rw [wo.ok _ _ g (a'.t.sched.paint g)]
    exact y.ok
  have left : (T.book f (a'.t.sched.paint f)).shelf.Active Y :=
    ⟨ok, y₀.healthy ok⟩
  obtain ⟨n, v, run⟩ := ChartBook.rebook sub (wo.matching _ sub Y) left y k
  refine ⟨_, ?_, p.delivers ox y₀ i n elig⟩
  have e : (Quote.Leg.refl ((T.book f _).quote Y left)).hom = .id _ :=
    Counter.Map.deskHom_id left.healthy
  have tender := off (.refl _) v (n.eligible elig)
  rw [e, Desk.Hom.script_id] at tender
  rw [run, Desk.Hom.script_comp]
  exact tender

theorem transit [DayLaw] [BookLaw] [SealLaw]
    (la : a.Lane f) (la' : a'.Lane g)
    (tempo : a.lastTempo = a'.lastTempo)
    (sub : f ⊆ g) (slots : f.slots = {j}) (slots' : g.slots = {j})
    (cross : P.Crosses U f a.t a'.t r)
    (jog : J.Runs f a.t a'.t j) (c : Seal.Mode) :
    ∃ ψ, Transit border f g j J a a' c r ψ := by
  have smaller := la'.mono sub la.nonempty
  obtain ⟨_, p⟩ := h.fly la smaller tempo cross jog c
  exact ⟨_, h.transit_of_bridge p smaller la' sub slots slots'⟩

end Enlisted
end Author.Album
end OAI.NumberTheory.Langlands.LatticeModifications
