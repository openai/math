module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heater
public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.ABI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw

/-!
# Joint tickets

Access to Basin (including the very Bolt financing used in its
proof), used to get K bookings and Punch for the matched procedure. File name not related to
Crown Province.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Basin

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
  {a : Dusk.Watch W T} {u : Theater W} {x : Poster u} {M : T.Lock}
  {v : Audience u a M} {z : Voice x v}
  {D : Daylight S} {d e : u.I}

/-- Common counter data. -/
abbrev Voice.banner (z : Voice x v) : Banner v.lineup x.face where
  ask := z.ask
  sched := Schedule.prefab x.offset x.slate.X
  pair := x.θ.pair
  left := x.θ.left
  right := x.θ.right
  w := x.θ.w
  hi := x.θ.hi
  j := 1

abbrev Voice.cell (z : Voice x v) (d : u.I) : Cell z.banner :=
  ⟨d, x.offset, u.ready.cradle, x.θ.D, x.θ.card⟩

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

omit [Reamp] [Serre.Available] in
lemma Voice.valid (l : (z.q d).Licensed D) (h : Hot v.lineup u.s.J) :
    (z.cell d).Valid h D x.slate.X :=
  ⟨rfl, l.scene⟩

abbrev Circuit (v : Audience u a M) (D : Daylight S) : Prop :=
  Empire v.lineup u.s.J D

open ArithmeticShtukas GlobalLanglandsGroup in
theorem Audience.circuit [W.Excellent] [T.Valid] [LevelPolicy T.K] [HasPicard T.K]
    (v : Audience u a M) (b : Basin.Basin W D)
    (ha : a.Stellar) (ret : Retains M) : Circuit v D := by
  unfold Circuit
  rw [v.lineup_table]
  have := u.nonempty
  exact b.above v.table u.s (u.entry_ready T) ret ha

namespace Circuit

variable (p : Circuit v D) (ok : x.Valid D)
include p ok

lemma award : Earn p.hot D x.face x.slate.X :=
  p.earn _ _ ok.nonempty fun _ => ok.short

lemma voice : ∃ z : Voice x v, z.United D :=
  let ⟨ask, h⟩ := (p.award ok).knot.earns x.offset
  ⟨⟨ask⟩, fun d => ⟨ok.safe, ok.covers, h d, M.unary_attained⟩⟩

/-- Accessing Bolt at this setup itself, for any two donors. -/
theorem bolt (l : (z.q d).Licensed D) (l' : (z.q e).Licensed D) :
    Storm.Bolt (z.cell d).rider x.t (z.cell e).rider x.t :=
  (p.award ok).bolt _ _ (Voice.valid l p.hot) (Voice.valid l' p.hot)

end Circuit

variable {I : Type} {U : UFrame I} {k : Deck U}

namespace Voice

variable (z : Voice x v) (d : u.I) (k : Deck U)
  (n : (v.seat.script.theme I).Records) (s : v.score U n)

abbrev Booked : Prop :=
  (z.q d).P.Booked x.t x.θ 1 U k n s

abbrev Trade : Prop :=
  (z.banner.counter.series k n).ReadsTatted ((z.cell d).rider.meet x.t U) (x.θ.high 1).Wide

/-- The Punch proposition doesn't depend on donor. -/
abbrev PaidPunch (x : Poster u) (v : Audience u a M)
    (n : (v.seat.script.theme I).Records) (s : v.score U n) : Prop :=
  Pair.Illum.Punch (f := W.hall.globe v.seat.dress) x.θ.pair U n s (x.θ.high 1).Wide

variable {z d k n s}

/-- Re-paying for the station at *any* booking on this circuit:
to pay Punch we can spend any Trade. In particular one from
the appointment itself by pairing against another donor. -/
lemma repay [Atrise.RectorAPI] (b : z.Booked d k n s) (g : z.Trade d k n) :
    PaidPunch x v n s :=
  Atrise.RectorAPI.punch W.hall v.seat.dress
    b.claim.ready b.claim.good (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) b.claim.resonates g

end Voice

namespace Circuit

variable (p : Circuit v D) (ok : x.Valid D)
include p ok

variable {n : (v.seat.script.theme I).Records}

lemma trade (l : (z.q d).Licensed D) (l' : (z.q e).Licensed D)
    (h : z.Rank d k n) : z.Trade d k n := by
  have := h.ci
  exact ((p.bolt ok l l').flux.couples h).1

variable [Atrise.RectorAPI]

/-- At this particular Desk or more generally with one license,
one booking to use everywhere licensed. -/
theorem enroll (l : (z.q d).Licensed D) (h : z.Rank d k n) :
    ∃ s, (∀ e, (z.q e).Licensed D → z.Booked e k n s) ∧
      Voice.PaidPunch x v n s := by
  have := h.ci
  obtain ⟨s, b⟩ := ((p.bolt ok l l).left h).1
  exact ⟨s, fun _ l' => ((p.bolt ok l l').booked ..).mp b,
    Voice.repay b (p.trade ok l l h)⟩

theorem council : Council x D v where
  voice := p.voice ok
  issue {_ _ _ _ d _} u h :=
    let ⟨s, b, paid⟩ := p.enroll ok (u d) h
    ⟨s, u, fun e => b e (u e), fun _ => paid⟩

open Wall in
theorem ticket (r : Reservoir) {i : (z.q d).Pad U}
    (l : (z.q d).Licensed D) (h : (z.q d).Rank i) :
    ∃ s, (z.q d).Ticketed D r none i s :=
  let ⟨s, b, paid⟩ := p.enroll ok l h
  ⟨s, l.ticketed r (b d l).bond paid⟩

end Circuit

open Wall in
/-- Re-finance even at an existing receipt: for the very ticket on this
receipt, we can issue its Punch via this Trade. -/
theorem Receipt.repay [Atrise.RectorAPI] (r : Reservoir)
    {i : (z.q d).Pad U} {s}
    (h : Receipt z D {i.card} i.data s)
    (g : z.Trade d {i.card} i.data) :
    (z.q d).Ticketed D r none i s :=
  (h.united d).ticketed r (h.booking d).bond (Voice.repay (h.booking d) g)

end OAI.NumberTheory.Langlands.LatticeModifications.Civic
