module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Perigone.Lock
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Criterion
public import OAI.NumberTheory.Langlands.LatticeModifications.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Diagnose
import OAI.NumberTheory.Langlands.LatticeModifications.Permit

/-!
# Matched bookings across a sector

Toward receipt issuance for a
reference audience, and matching users against this reference at the
very same Era appointment, even with year-by-year equality of trays.
Either can go first in obtaining rank solutions. Only the reference
needs booking across all donors. About setting up for assay, not e.g.
triggering cofinal comparison.

Issuance credential: `Council`. This file proves matching given
issuance (actually even on the more general locus of any receipt).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Clearance Slam Couture
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Solo.Verdigris Dais Wall Perigone

variable {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
  {a : Dusk.Watch W T} {u : Theater W} {x : Poster u} {M R : T.Lock}
  {v : Audience u a M} {g : Audience u a R} {b : Voice x v} {z : Voice x g}
  {I : Type} {U : UFrame I} {k : Deck U}
  {m : entries v.seat I} {n : entries g.seat I}
  {D : Daylight S} {d : u.I}

abbrev Audience.coat (v : Audience u a M) (g : Audience u a R)
    (j : Audience u a (joint M R)) : Coat v.seat g.seat :=
  ⟨j.seat, lit M R, peek M R⟩

namespace Voice

abbrev balcony (b : Voice x v) (z : Voice x g) (d : u.I) : Balcony (b.q d).P :=
  { (z.q d).P with }

/-- Rank at appointment, checked at this donor. -/
abbrev Rank (b : Voice x v) (d : u.I) (k : Deck U) :=
  (b.q d).p.RankDeck (b.q d).Facet k

lemma lit (b : Voice x v) (z : Voice x g) (d : u.I) (j : Audience u a (joint M R)) :
    (v.coat g j).Lit (b.balcony z d) :=
  ⟨j.turn d, rfl, rfl⟩

lemma Rank.move (h : b.Rank d k m) (e : u.I) : b.Rank e k m :=
  ⟨⟨h.ne, h.under, h.covers⟩, h.ok⟩

lemma Rank.ci (h : b.Rank d k m) : U.CI :=
  let ⟨_, c⟩ := h.under.nonempty
  (h.under.valid.tempo _ c).ci

lemma Rank.at_face (h : b.Rank d k m) {f : Face} (ne : f.Nonempty) (cv : k.Covers f) :
    (b.q d).p.RankDeck f k m :=
  ⟨⟨ne, h.under, cv⟩, h.ok⟩

lemma window (z : Voice x g) (e : u.I) {r s a₀} (h : (b.q d).Window D r s a₀) :
    (z.q e).Window D r s a₀ :=
  ⟨h.stock, h.sparks, h.mem⟩

variable [VelocityKit.{0}]

def United (z : Voice x g) (D : Daylight S) : Prop :=
  ∀ e, (z.q e).Licensed D

lemma rank (l : (b.q d).Licensed D) (under : k.Under x.face)
    (cover : k.Covers x.drop.pair.face) :
    ∃ m, b.Rank d k m :=
  l.viable.request_rank under (b.q d).nonempty cover

/-- Use either way: user first, or reference first. -/
theorem Rank.counterpart (h : b.Rank d k m) (l : (z.q d).Licensed D) :
    ∃ n : entries g.seat I, z.Rank d k (matchTo m n) :=
  let ⟨n, r⟩ := rank l h.under h.covers
  ⟨n, match_rank h.ok.tray r⟩

section
variable [Reamp.{0}]
  (l : (b.q d).Licensed D) (r : b.Rank d k m)
  (l' : (z.q d).Licensed D) (r' : z.Rank d k n)
  {f : Face}
include l r l' r'

/-- Same masses at the other calendar. Even at every covered face. -/
theorem transfer (ne : f.Nonempty) (cv : k.Covers f)
    {y c} (t : Tender U v.seat m y f c) :
    Tender U g.seat n y f c := by
  have a : Tender U g.seat n y f
      (c * (S.clock.vol x.offset / S.clock.vol x.offset) ^ f.slots.card) :=
    t.cross (J := b.balcony z d) l.viable.toFits (r.at_face ne cv)
      l'.viable.toFits (r'.at_face ne cv)
  rw [div_self (S.clock.vol_pos x.offset).ne', one_pow, mul_one] at a
  exact a

open Pair.Illum Cuisine.Tide
variable (p : Pearl (b.q d).P.playing U m f)
  (side : f = (b.q d).θ.pair.fx ∨ f = (b.q d).θ.pair.fy ∨ f = (b.q d).Facet)
include p side

theorem transfer_pearl : Tender U g.seat n p.toBuoy f 1 := by
  have info : f.Nonempty ∧ f ⊆ (b.q d).Facet := by
    rcases side with rfl | rfl | rfl
    · exact ⟨⟨_, (b.q d).θ.left.property⟩, Finset.subset_union_left⟩
    · exact ⟨⟨_, (b.q d).θ.right.property⟩, Finset.subset_union_right⟩
    · exact ⟨(b.q d).nonempty, Finset.Subset.refl _⟩
  exact transfer l r l' r' info.1 (fun _ hc => info.2.trans (r.covers _ hc))
    (tender_pearl _ _ p)

/-- The exact same buoy even for Pearls, given tray equality as at
the matched locus. -/
abbrev carry (hp : (z.q d).P.Spun (z.q d).θ U n) (e : m.tray = n.tray) :
    Pearl (z.q d).P.playing U n f := by
  have prime : Primed U (g.seat.dials I) (fun _ => S.clock.totalDim) f n := by
    rcases side with rfl | rfl | rfl
    · exact hp.l
    · exact hp.r
    · exact hp.xy
  have mark : p.mark = n.mark f := p.marked.trans (congrArg (Roster.mark · f) e)
  have t := transfer_pearl l r l' r' p side
  have ok := buoy_valid (a := p.toBuoy) prime t.focal t.limit
  refine ⟨p.toBuoy, mark, ok.1, ?_⟩
  rw [Hold.Wave, ← mark]
  exact ok.2

end

end Voice

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

abbrev Audience.score (g : Audience u a R) (U : UFrame I) (n : entries g.seat I) :=
  Cuisine.Recipe U ((g.seat.years I).lamp n) (Anchor.Plaque S)

/-- One recipe, with punch and sector-wide booking. -/
structure Receipt (z : Voice x g) (D : Daylight S) (k : Deck U) (n : entries g.seat I)
    (s : g.score U n) : Prop where
  united : z.United D
  booking (e : u.I) : (z.q e).P.Booked (z.q e).t (z.q e).θ 1 U k n s
  punch (e : u.I) : Pair.Illum.Punch (f := W.hall.globe g.seat.dress)
    (z.q e).θ.pair U n s ((z.q e).θ.high 1).Wide

/-- Reference commission: joint voice with licenses, and receipt
issuance for any such voice at any rank appointment. -/
structure Council (x : Poster u) (D : Daylight S) (g : Audience u a R) : Prop where
  voice : ∃ z : Voice x g, z.United D
  issue {I : Type} {U : UFrame I} {k : Deck U} {n} {d : u.I} {z : Voice x g} :
    z.United D → z.Rank d k n → ∃ s, Receipt z D k n s

namespace Receipt

lemma rank {s} (h : Receipt z D k n s) (d : u.I) :
    z.Rank d k n :=
  (h.booking d).rank

/-- Covers the very same appointment at any donor. -/
theorem ticketed {i : (z.q d).Pad U} {s} (h : Receipt z D {i.card} i.data s)
    (r : Reservoir) :
    (z.q d).Ticketed D r none i s :=
  (h.united d).ticketed r (h.booking d).bond (h.punch d)

/-- Setting for comparison with this reference. -/
theorem couple {s} (h : Receipt z D k (matchTo m n) s)
    (l : (b.q d).Licensed D) (r : b.Rank d k m)
    (j : Audience u a (joint M R)) :
    Couple (b.balcony z d) (v.coat g j) (b.q d).t (b.q d).θ 1 D k m n s :=
  ⟨l.scene, r, l.attain, (h.united d).scene, h.booking d, b.lit z d j⟩

/-- Reference first: match to it by a new user appointment.
Use `matchTo n m` as the user's records; then that tray override in the
reference calendar literally gives back n. -/
theorem reverse {s} (h : Receipt z D k n s) (l : (b.q d).Licensed D) :
    ∃ m : entries v.seat I, b.Rank d k (matchTo n m) ∧
      ∀ j, Couple (b.balcony z d) (v.coat g j) (b.q d).t (b.q d).θ 1 D k (matchTo n m) n s :=
  let ⟨m, r⟩ := (h.rank d).counterpart l
  ⟨m, r, couple h l r⟩

open Pair.Illum

theorem transfer_pearl {s} (h : Receipt z D k n s)
    (l : (b.q d).Licensed D) (r : b.Rank d k m)
    {f} (p : Pearl (b.q d).P.playing U m f)
    (side : f = (b.q d).θ.pair.fx ∨ f = (b.q d).θ.pair.fy ∨ f = (b.q d).Facet) :
    Tender U g.seat n p.toBuoy f 1 :=
  Voice.transfer_pearl l r (h.united d) (h.rank d) p side

/-- At this reference kernel (e.g., as queried by the joint comparison
at a mask), the very same raw representatives of it are achievements
at *every* donor, by `Prompt`. -/
theorem prompt {s} (h : Receipt z D k (matchTo m n) s)
    (law : AssayLaw W D) (l : (b.q d).Licensed D) (r : b.Rank d k m)
    (p : Pearl (b.q d).P.playing U m (b.q d).Facet)
    (high : ((b.q d).θ.high 1).Wide p.fare)
    (Ω) (e : u.I) :
    Prompt (z.q e).P (z.q e).t (z.q e).θ 1 U (matchTo m n) p.toBuoy Ω
      (bookedValue (b.balcony z d) (b.q d).θ k m n s p.toBuoy Ω) :=
  law.prompt (h.united e).scene (h.booking e)
    (h.transfer_pearl l r p (.inr (.inr rfl))) high zero_lt_one Ω

end Receipt

/-- User appointment first: choose the reference calendar and obtain
receipt there. Thus `Receipt.couple` for a licensed user. -/
theorem Council.forward (c : Council x D g) (hz : z.United D) (r : b.Rank d k m) :
    ∃ (n : entries g.seat I), ∃ s, Receipt z D k (matchTo m n) s :=
  let ⟨n, r⟩ := r.counterpart (hz d)
  ⟨n, c.issue hz r⟩

/-- Appointment syntax also suitable for the reference at any donor. -/
abbrev Audience.pad (g : Audience u a R) (c : Card U)
    (n : entries g.seat I) : (g.seat.script.theme I).Pad U :=
  ⟨c.shape, c.tempo, c.name, n⟩

lemma Receipt.all_donors {c : Card U} {s} (h : Receipt z D {c} n s) (r : Reservoir)
    (e : u.I) :
    (z.q e).Rank (g.pad c n) ∧ (z.q e).Ticketed D r none (g.pad c n) s :=
  ⟨h.rank e, h.ticketed r⟩

/-- Given a user's desk appointment, a reference receipt:
compatible appointment, across donors, ready for assay.
See also `Receipt.all_donors`. -/
theorem Council.desk (c : Council x D g) (hz : z.United D)
    (l : (b.q d).Licensed D) {i : (b.q d).Pad U} (r : (b.q d).Rank i) :
    ∃ (n : entries g.seat I), ∃ s, Receipt z D {i.card} (matchTo i.data n) s ∧
      ∀ j, Couple (b.balcony z d) (v.coat g j) (b.q d).t (b.q d).θ 1 D {i.card} i.data n s :=
  let ⟨n, s, h⟩ := c.forward hz r
  ⟨n, s, h, h.couple l r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Civic
