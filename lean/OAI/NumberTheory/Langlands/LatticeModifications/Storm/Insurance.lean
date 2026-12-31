module
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Bolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View

/-!
# Twilight-insured duo issue

The law of simultaneous high purchase under short-palette row coverage
and repetition, at a fixed era day. Even the diagonal case is interesting:
it yields an Era booking with tatted receipts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
set_option autoImplicit false
open ArithmeticIntersections Arith Supply ArithmeticShtukas Gig Choreo Twilight Dawnfold

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S}

abbrev Rider.rower {c : Counter W} {a : S.QuakeShape} (r : Rider c a)
    {Y : WireSys W.bg.N} (i : Slip Y r.out) : Rower S c.seat.sys Y :=
  ⟨r.out, r.l, r.turn, i⟩

structure Insurance (W : Palace S) (D : Daylight S) : Prop where
  bolt {c : Counter W} {Y : WireSys W.bg.N} [Y.Attained] [Y.Independent]
    (v : View S c.seat.sys Y) (x : Col → S.clock.Color)
    (r s : Rider c v.style.a)
    (ir : Slip Y r.out) (is_ : Slip Y s.out)
    (nr : v.style.Ready r.l) (ns : v.style.Ready s.l) :
    v.Repeats →
    (∀ f y, v.style.Short r.p f y → v.style.Short s.p f y →
      ∃ L, v.Sees (r.rower ir) f y L ∧ v.Sees (s.rower is_) f y L) →
    v.style.Short r.p c.face x → v.style.Short s.p c.face x →
    r.n = nr.cradle → s.n = ns.cradle →
    r.Scene (v.style.near r.l x) D → s.Scene (v.style.near s.l x) D →
    Bolt r (v.style.near r.l x) s (v.style.near s.l x)

lemma Insurance.pass (h : Insurance W D)
    {P : Solo.Stay W} {Y : WireSys W.bg.N} [Y.Attained] [Y.Independent]
    (v : View S P.seat.sys Y) (i : Slip Y P.out) (ready : v.style.Ready P.l)
    {x : Col → S.clock.Color} {θ : Tune P.l v.style.a} {j : ℚ}
    (rep : v.Repeats)
    (see : ∀ f y, v.style.Short P.p f y →
      v.Seen ⟨P.out, P.l, P.turn, i⟩ f y)
    (short : v.style.Short P.p P.face x)
    (n : θ.n = ready.cradle)
    (scene : P.Scene (v.style.near P.l x) θ j D) :
    Pass P (v.style.near P.l x) θ j := by
  let r := rider P θ j
  change Pass r.stay (v.style.near r.l x) r.tune (counter P θ j).j
  refine (h.bolt (c := counter P θ j) v x r r i i ready ready rep ?_
    short short n n scene scene).left
  intro f y sf _
  obtain ⟨L, seen⟩ := see f y sf
  exact ⟨L, seen, seen⟩

/-- A consequence of the insured agreement even at the level of year
receipts: all readings work at either donor if they work at one. -/
lemma Bolt.reads_iff {a : S.QuakeShape} {c : Counter W}
    {r s : Rider c a} {t : r.Place} {u : s.Place}
    (bolt : Bolt r t s u)
    {I : Type} {U : UFrame I} [U.CI] {d : Deck U} {m}
    (k : r.rank t d m) {z}
    (cz : (c.series d m).Covers c.high.Wide z)
    (Ω) (p) :
    (c.series d m).Reads (r.meet t U) z Ω p ↔
    (c.series d m).Reads (s.meet u U) z Ω p := by
  obtain ⟨_,b⟩ := (bolt.left k).1
  have b' := (bolt.booked ..).mp b
  exact (bolt.flux.couples k).2.2.reads_iff
    b.claim.resonates.audited b'.claim.resonates.audited cz Ω p

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
