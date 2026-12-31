module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
public import OAI.NumberTheory.Langlands.LatticeModifications.Dais.License

/-!
# Station geometry over a sector

Towards horizontal deployment of Exchange (P4 §101). Syntax for a lineup with common
scope over the whole sector; thus even though donors and turns
vary, we can literally reuse palettes, events, marking data,
horizontal agendas, etc. This file does not assert the
prerequisites for deploying stations at horizontal levels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Clearance Slam Couture
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}


/-- Place and embedding (tied to our Palace), at a strong prime. -/
structure Sector (W : Palace S) where
  p : Nat.Primes
  strong : S.Strong p
  l : S.Scope p
  cast : l.τ = W.P.cast S.split l.v

namespace Sector

variable (u : Sector W)

/-- The entire sector. -/
abbrev I := {e // W.sector u.p e = u.l.v}

theorem nonempty : Nonempty u.I :=
  let ⟨e, h⟩ := W.sector_surjective u.p u.l.v
  ⟨e, h⟩

/-- As a Solo donor with definitionally common scope. -/
abbrev donor (d : u.I) : Solo.Donor W :=
  ⟨u.p, u.strong, d.val, u.l⟩

variable (T : Tower W.B) [Absorption T.K]

/-- Stationary hierarchy uses these entries. -/
abbrev entry (d : u.I) : Dusk.Entry W T :=
  Dusk.enter W T u.p d.val ⟨u.l⟩ u.strong

theorem entry_scope (d : u.I) : (u.entry T d).l = u.l := by
  refine FieldSetup.Scope.ext d.property ?_
  change W.P.cast S.split (W.sector u.p d.val) = u.l.τ
  rw [d.property, u.cast]

end Sector

structure Theater (W : Palace S) extends Sector W where
  s : Style S
  ready : s.Ready l

namespace Theater

variable (u : Theater W)

lemma entry_ready (T : Tower W.B) [Absorption T.K] (d : u.I) :
    u.s.Ready (u.entry T d).l := by
  change u.s.Ready (p := u.p) (u.entry T d).l
  rw [u.entry_scope T d]
  exact u.ready

lemma neutral {l : S.Scope u.p} (h : u.s.Ready l) (b : Bool) :
    Neutral l.perm (u.s.a.profile b).word := by
  cases b
  · exact h.neutral
  · simp only [FieldSetup.QuakeShape.profile, ← u.s.a.arr_eq h.ordinary]
    exact h.neutral

abbrev g : Rise u.l Unit := Rise.single u.s.a (u.neutral u.ready)

end Theater

/-- Pair event, thinning, larger palette for ordinary cuts,
and reference. Using the style's prescribed cradle. -/
structure Poster (u : Theater W) where
  slate : Slate S
  drop : Drop slate
  w : S.clock.Panel → ℝ
  soil : Domain S.clock
  card : TariffCard
  face : Face
  offset : S.Leg → ℝ

variable {u : Theater W}

namespace Poster
variable (x : Poster u)

abbrev event : Event x.slate u.g := ⟨u.ready.cradle, x.w, x.soil, x.card⟩

structure Valid (D : Daylight S) : Prop where
  safe : x.event.Safe D
  covers : x.drop.pair.face ⊆ x.face
  short : u.s.Short u.p x.face x.slate.X

lemma Valid.nonempty {x : Poster u} {D} (h : x.Valid D) : x.face.Nonempty :=
  ⟨_, h.covers (Finset.mem_union_left _ x.drop.pinG)⟩

end Poster

variable {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
    {a : Dusk.Watch W T} {M : T.Lock}

/-- Placement data at level M. -/
structure Audience (u : Theater W) (a : Dusk.Watch W T) (M : T.Lock) where
  dress : RankDress M.unary.op W.M

namespace Audience

variable (v : Audience u a M)

abbrev seat : Seat W := ⟨M.unary, v.dress⟩

abbrev turn (d : u.I) : v.seat.sys.Emb (u.donor d).out.sys :=
  (a.sheet (u.entry T d).donor).still.comp M.unarySub.incl

/-- Lineup allowing a variable scope (to compare with Dusk). -/
abbrev atScopes (l : u.I → S.Scope u.p) (r : ∀ d, u.s.Ready (l d)) :
    Lineup W u.I where
  a := u.s.a
  seat := v.seat
  donor d := { u.donor d with l := l d }
  turn d := v.turn d
  neutral d := u.neutral (r d)

/-- Common scope, lineup through all donors. -/
abbrev lineup : Lineup W u.I :=
  v.atScopes (fun _ => u.l) (fun _ => u.ready)

lemma lineup_eq :
    v.lineup = v.atScopes (fun d => (u.entry T d).l) (u.entry_ready T) := by
  have h : ∀ (l : u.I → S.Scope u.p), l = (fun _ => u.l) → ∀ r,
      v.lineup = v.atScopes l r := by
    rintro _ rfl _
    rfl
  exact h _ (funext (u.entry_scope T)) _

abbrev host (x : Poster u) (d : u.I) : Dais.Host W where
  donor := u.donor d
  seat := v.seat
  turn := v.turn d
  g := u.g
  s := x.slate
  e := x.event
  ribbon := x.drop
  face := x.face
  offset := x.offset

end Audience

/-- Appointment setting: agenda shared (even if we may use
this for just one donor). -/
structure Voice (x : Poster u) (v : Audience u a M) where
  ask : v.seat.script.Request

namespace Voice
variable {x : Poster u} {v : Audience u a M} (b : Voice x v)

abbrev q (d : u.I) : Dais.Topic W where
  P := {
    u.donor d with
      seat := v.seat
      turn := v.turn d
      face := x.face
      ask := b.ask
      sched := Schedule.prefab x.offset x.slate.X
      offset := x.offset }
  g := u.g
  s := x.slate
  e := x.event
  ribbon := x.drop

end Voice

variable [VelocityKit.{0}]

/-- Standard singleton agenda. -/
abbrev Audience.user (v : Audience u a M) (x : Poster u) (d : u.I) : Voice x v :=
  ⟨(v.host x d).topic.P.ask⟩

lemma Audience.user_q (v : Audience u a M) (x : Poster u) (d : u.I) :
    (v.user x d).q d = (v.host x d).topic := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Civic
