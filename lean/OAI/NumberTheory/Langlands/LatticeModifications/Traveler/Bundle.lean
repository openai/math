module

public import OAI.NumberTheory.Langlands.LatticeModifications.HorizonPulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.Comb
public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.OZeroRead
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler.Wide
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Activation
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Coastal.Beacon
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal

/-!
# Bringing ordinary availability to the appointment

Consolidate some entry steps from ordinary assumptions for obtaining
the Travel inputs on a single schedule (thus for issuing shared point
stamps and appointing with shared ordinary cuts). Also, under
alignment hypotheses at placements (Basin Tables refining
Gal), this entry needs no joint ordinary premise.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Traveler
open _root_.Filter ArithmeticIntersections Arith Supply Filigree Legation.Table Billet Pomade Pomade.Clock

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {R : Type} {L : Lineup W R}
  {f : Face} (i : Infusion L f) (X : Col → S.clock.Color)

theorem infusion_exists (L : Lineup W R) (f : Face) : Nonempty (Infusion L f) := by
  obtain ⟨s⟩ := seasoning_exists (L.a.nodup false)
  choose c atSlot fresh using fun j : f.slots => extra_column (slice f j) j
  exact ⟨⟨s, fun j _ => c j, fun j _ => atSlot j, fun j _ => fresh j⟩⟩

abbrev extra (j : f.slots) (u : Lift) : Face := insert (i.col j u) (slice f j)

lemma sip (j u) : L.Sip f X (extra i j u) (i.hue X j u) :=
  extension_sip i.s u j.2 (i.atSlot j u) (i.new j u)

variable [VelocityKit.{0}]

/-- Desired fee jobs can all be met through this clock. (The ordinary input may
instead be `Budget`, if also choosing the clock.) -/
def Through (θ : UFrame ℕ) : Prop :=
  ∀ a, ∀ᶠ k in θ.f, i.cost X a k

/-- Travel inputs 1 (find a place at a finite lineup with good
geometry; nonemptiness separate), 4 (choose issuing timetable
enabling appointments), 5 (sharing criteria for appointments and for
vanishing, through specific seasoning). 2 and 3 (good exhibits with
disjoint coins etc.; slate, slot, palette) are separate; we do not
construct them here. Here the exhibits should even be Coastal. -/
structure Bundle (q : Legation.Table) : Prop where
  ready : L.Ready
  rushes : q.Rushes
  hydra (h : Face) {g : Face} : g ⊆ f → q.Hydra (L.pack h X).row g
  taste {m : L.Seal} (e : Exhibit L m) : e.Coastal → Taste e (window q) f X i.s

variable {θ : UFrame ℕ} {i X}

theorem through_iff [Finite R] (t : Fast θ) :
    Through i X θ ↔ i.Allows X (clock θ) := by
  constructor
  · intro h
    exact ⟨hydra_of_jobs t.1 (fun A n => h (A, n, none)),
           fun j u => slow_of_added t.1 (fun A d d' n => h (A, n, some (j, u, d, d')))⟩
  · rintro ⟨hydra, slow⟩ ⟨A, n, _ | ⟨j, u, d, d'⟩⟩
    · exact jobs_of_hydra t.1 hydra A n
    · exact added_of_slow t.1 (slow j u) A d d' n

/-- In the aligned case we'll even have unscheduled availability. This
gives scheduled availability. -/
theorem allows_of_trip (i : Infusion L f) (T : Legation.Table)
    (trip : L.Trip f X) : i.Allows X T := by
  refine ⟨fun U A z rate _ => trip.hydrated U A z rate, ?_⟩
  intro j u I U A z _ _ slots _ C w useC _ _ face _ _ _ _ _ d d'
  obtain ⟨m, win⟩ := trip.arid _ _ (sip i X j u) U C w
    ⟨useC, by rw [slots_extended slots face, Finset.card_singleton]⟩
  exact ⟨m, win d, win d'⟩

/-- A common plan for these positions, even reaching through decks not on
a clock. Can be used for each of the ordinary appointments. -/
def Passport (L : Lineup W R) (h : Face) (X : Col → S.clock.Color) : Prop :=
  ∃ m : L.seat.script.Plan, ∀ (d : R) {I : Type} {U : UFrame I} {g : Face} (e : Deck U),
    e.Under h → g.Nonempty → e.Covers g →
    ∃ n, (((L.pack h X).pulp d).target I).OK e n ∧ ∀ i w, L.turn d (m w) = n.plan i w

open Solo

theorem passport_of_knot (k : L.Knot f X) : Passport L f X := by
  obtain ⟨a, works⟩ := k
  refine ⟨(Agenda.autoPlan a).repair, ?_⟩
  intro d I U g e under ne covers
  let t := (L.t X d).sched
  let P := { ((L.pack f X).pulp d) with
              ask := ⟨a, (W.bg.fuel S).regulator t⟩, sched := t, offset := 0 }
  have v : P.Viable := works d t 0 (by intro _ _; rw [sub_self, ClockData.shift_zero])
  have r : P.RankDeck g e ((P.patch I).button e.tray) :=
    ⟨⟨ne, under, covers⟩, Theme.Patch.ok_button under.valid (v.can under)⟩
  exact ⟨_, r.realize_ok v, fun _ _ => rfl⟩

open FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk Twilight

variable {T : Tower W.B} [T.ProductLaws]
  {z : Basin.Table W T R} {a : S.QuakeShape}
  [Finite R]

-- Below: `n` is the shape-neutrality hypothesis (`Table.lineup`).

omit [VelocityKit] in
lemma ready {n} (ord : a.Ordinary) (leg : Nonempty S.Leg) :
    (z.lineup a n).Ready where
  finite := inferInstance
  attained := z.level.unary_attained
  independent := inferInstanceAs z.level.unary.Independent
  ordinary := ord
  ramp _ := .free
  leg := leg

variable [W.Excellent] [T.Valid] [LevelPolicy T.K] [HasPicard T.K]
  {s : Style S}

/-- Short palettes at a level refining Gal. The style specifies the leg
list and the mask in the alignment test below; here we don't require
actual alignment. -/
structure Place (z : Basin.Table W T R) (s : Style S) (f : Face)
    (X : Col → S.clock.Color) : Prop where
  le : z.level.H ≤ (gal W T).H
  star : z.watch.Stellar
  leg : Nonempty S.Leg
  ord : s.a.Ordinary
  short (d : R) : s.Short (z.donor d).p f X

namespace Place

theorem bundle_of_allows {n} (p : Place z s f X) {q : Legation.Table} (r : q.Rushes)
    {i : Infusion (z.lineup s.a n) f} (a : i.Allows X q) : Bundle i X q := by
  refine ⟨ready p.ord p.leg, r, ?_, ?_⟩
  · intro h g sub I U A k rate permit
    exact a.hydra U A k { rate with face := rate.face.trans sub } permit
  intro m e coastal
  have bright := coastal.bright p.le p.star p.ord s.J p.short
  refine ⟨fun d => (p.short d).clear, ?_⟩
  intro k hk u
  let j : f.slots := ⟨k, hk⟩
  exact ⟨_, i.atSlot j u, i.new j u, a.slow j u,
    fun x y hy => bright x y hy _ _ (sip i X j u)⟩

theorem bundle {n} (p : Place z s f X) (t : Fast θ) {i : Infusion (z.lineup s.a n) f}
    (h : Through i X θ) : Bundle i X (clock θ) :=
  p.bundle_of_allows t.rushes ((through_iff t).mp h)

theorem exists_bundle {n} (p : Place z s f X) {i : Infusion (z.lineup s.a n) f}
    (h : i.Budget X) : ∃ θ, Fast θ ∧ Bundle i X (clock θ) := by
  obtain ⟨θ, t, a⟩ := h.exists_clock
  exact ⟨θ, t, p.bundle_of_allows t.rushes a⟩

variable [Nonempty R] [Reamp.{0}] [Serre.Available.{0}] {D : Daylight S}

omit [Finite R] in
theorem allows_of_ready {n} (p : Place z s f X) (b : Basin.Basin W D)
    (ready : ∀ d, s.Ready (z.entry d).l) (ne : f.Nonempty)
    (i : Infusion (z.lineup s.a n) f) (q : Legation.Table) : i.Allows X q := by
  have empire := b.above z s ready p.le p.star
  exact allows_of_trip i _ (empire.earn f X ne p.short).trip

omit [Finite R] in
theorem passport {n} (p : Place z s f X) (b : Basin.Basin W D)
    (ready : ∀ d, s.Ready (z.entry d).l) (ne : f.Nonempty) :
    Passport (z.lineup s.a n) f X :=
  passport_of_knot ((b.above z s ready p.le p.star).earn f X ne p.short).knot

end Place
end OAI.NumberTheory.Langlands.LatticeModifications.Traveler

/-!
## Economic reading of the ordinary hypothesis

The station on each job is valid. Instead of the abstract cashability
criteria through the clock, we'd even be fine assuming ordinary joint
saturation measured using arbitrarily long windows. Namely, this implies
the needed fee payments.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Traveler
open _root_.Filter ArithmeticIntersections Arith Supply Filigree Legation.Table Billet Pomade Pomade.Clock Tender

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {R : Type}

abbrev Cut (L : Lineup W R) (A : Badges) :=
  Bid S (fun _ : ℕ => L.seat.sys) (lot A zoom)

abbrev assay (L : Lineup W R) (X) (d : R) :=
  Terrain.land (fun _ => L.t X d) (L.t X d) zoom

variable {L : Lineup W R} {f : Face}
  (i : Infusion L f) (X : Col → S.clock.Color)
  {θ : UFrame ℕ}

open Twilight
variable {J : S.Leg → Bool}

/-- Ready with short colors. -/
structure Venue (L : Lineup W R) (J : S.Leg → Bool) (f : Face)
    (X : Col → S.clock.Color) : Prop where
  ready : L.Ready
  short (d : R) : (L.style J).Short (L.donor d).p f X

variable {X}

omit [VelocityKit] in
lemma Venue.valid (v : Venue L J f X) (t : Fast θ) {A} (s : Sample f A) (d : R) :
    (assay L X d).Valid θ A := by
  have fit := v.ready.fits d (v.short d).clear
  exact (fit.legal.climate (.of_forall fun _ => rfl)).valid (s.rate t.1).toOn

omit [VelocityKit] in
lemma Venue.extra (v : Venue L J f X) (j u) :
    Venue L J (extra i j u) (i.hue X j u) :=
  ⟨v.ready, fun d => (sip i X j u).short d (v.short d)⟩

variable [W.Excellent]
variable (X)

abbrev inspector (L : Lineup W R) (d : R) :=
  W.sampler _ (L.donor d).e (L.donor d).l (fun _ => L.a)

/-- Saturation through the clock, using arbitrarily wide window measurements. -/
structure Cleared (θ : UFrame ℕ) (X : Col → S.clock.Color)
    {A} (m : Cut L A) (d : R) : Prop where
  rank : Ordinary.Fits θ (fun k => (L.t X d).unit W.bg.gears (lot A zoom k))
    ((L.t X d).sched.harvest A) (fun k => L.turn d (m k))
  samples : ∀ n ε, 0 < ε → ∀ᶠ k in θ.f,
    (inspector L d).Wide (L.t X d) (lot A zoom k) n ε (L.turn d (m k))

structure Clearance (θ : UFrame ℕ) : Prop where
  base (A) : Sample f A → ∃ m : Cut L A, ∀ d, Cleared θ X m d
  added (j : f.slots) (u A) : Extra (slice f j) (i.col j u) A →
    ∀ d d', ∃ m : Cut L A, ∀ b, Cleared θ (i.hue X j u) m (Pomade.Clock.pair d d' b)

variable {i X}

lemma Cleared.wins {A} {m : Cut L A} {d} (c : Cleared θ X m d)
    (v : (assay L X d).Valid θ A) : ((L.pack f X).row d).Wins θ A zoom m := by
  let o := (L.donor d).out
  have reader : (inspector L d).Valid := (W.reader _ _ _ _).valid
  refine (Terrain.pass_iff o v (fun k => L.turn d (m k))).mpr ?_
  exact (Terrain.prize_iff o _).mpr ⟨c.rank, reader.hits_of_wide v c.samples⟩

theorem Clearance.through [Finite R] (c : Clearance i X θ) (v : Venue L J f X)
    (t : Fast θ) : Through i X θ := by
  rintro ⟨A, n, _ | ⟨j, u, d, d'⟩⟩
  · by_cases h : Sample f A
    · obtain ⟨m, hm⟩ := c.base A h
      have win (d) : ((L.pack f X).row d).Wins θ A zoom m :=
        (hm d).wins (v.valid t h d)
      exact (cashable_of_wins ⟨m, win⟩ n).mono fun _ r _ => r
    · exact .of_forall fun _ s => (h s).elim
  · by_cases h : Extra (slice f j) (i.col j u) A
    · obtain ⟨m, hm⟩ := c.added j u A h d d'
      let rows := (L.pack (extra i j u) (i.hue X j u)).row ∘ Pomade.Clock.pair d d'
      have win (b) : (rows b).Wins θ A zoom m :=
        (hm b).wins (f := extra i j u) ((v.extra i j u).valid t h.sample _)
      exact (cashable_of_wins ⟨m, win⟩ n).mono fun _ r _ => r
    · exact .of_forall fun _ s => (h s).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Traveler

namespace OAI.NumberTheory.Langlands.LatticeModifications.Traveler
open ArithmeticIntersections FundamentalCurve ArithmeticShtukas Arith Filigree Dusk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  (W : Palace S) (T : Tower W.B)

/-- For the Lie-level recipe: even Gal itself suffices. -/
lemma gal_quotient : ∃ q : LieQuotient T.K, q.kernel = (gal W T).H := by
  have : DiscreteTopology (T.K ⧸ (gal W T).H) :=
    QuotientGroup.discreteTopology_iff.mpr (gal_open _ _)
  refine ⟨⟨_, (gal W T).normal, ?_⟩, rfl⟩
  have := (gal W T).normal
  exact IsLie.isCompactLie _

end OAI.NumberTheory.Langlands.LatticeModifications.Traveler
