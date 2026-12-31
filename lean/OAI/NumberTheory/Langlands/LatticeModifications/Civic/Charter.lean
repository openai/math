module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Split

/-!
# Civic procedures for Exchange

Here is the proposition we aim for at Ambient.
No assaying law as such is included (see e.g. Verdigris for
the K comparison law, using the matches supplied here).

* We offer a receipt at Gal even before the ordinary input
  for a user; can compare with that appointment. We can
  also start with the user's appointment and get a
  matched Gal receipt.
* Thus the Gal appointment's very ordinary records can
  serve as reference before the input. We offer a spelling
  for a sufficient ordinary input here: on a yearwise unary
  word of the Gal appointment. Another is Sample.
* Gal procedures even at levels retaining Gal.
* W and K procedures modular. E.g., eligibility of fans
  independent of even which agenda is chosen.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Clearance Slam Couture
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Dais Moray Filigree Wall Reactor _root_.Filter

variable {u : Theater W} {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
    {a : Dusk.Watch W T} {M R : T.Lock}

abbrev Retains (M : T.Lock) := M.H ≤ (Dusk.gal W T).H

omit [Absorption T.K] [T.ProductLaws] in
lemma Retains.fixed (h : Retains M) : Fixed M := by
  intro k hk e x
  exact Reactor.fixed_large M k ⟨hk, h hk⟩ e x

/-- Row with the literal Dusk entry, for use in Reactor.
Agrees with sector data (`Poster.row_eq`). -/
abbrev Poster.row (x : Poster u) (a : Dusk.Watch W T) (M : T.Lock) (d : u.I) :=
  Reactor.row a M (u.entry T d) u.s x.slate.X

lemma Poster.row_eq (x : Poster u) (v : Audience u a M) (d : u.I) :
    x.row a M d = ⟨(u.donor d).out, u.l, _, v.turn d, x.t⟩ := by
  let row (l : S.Scope u.p) : Legation.Row S (B := W.bg) M.unary :=
    ⟨(u.donor d).out, l, _, v.turn d, u.s.near l x.slate.X⟩
  exact congrArg row (u.entry_scope T d)

/-- Yearwise criterion: some unary signal reached from user level,
measured by ordinary horizontal records of a reference appointment. -/
def Signal {I : Type} (U : UFrame I) (M : T.Lock) (g : Audience u a R)
    (n : (g.seat.script.theme I).Records) : Prop :=
  ∃ᶠ i in U.f, ∃ w : Sigils, w ⊆ (n.tray i).sigils ∧
    w.forget.slots.card = 1 ∧
    Reached M.unarySub.incl (R.unarySub.incl (n.plan i w))

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Charter (u : Theater W) (a : Dusk.Watch W T) (D : Daylight S)
    (r : Reservoir) (c : Census) : Prop where
  /- Even before Poster -/
  audience (M : T.Lock) : Nonempty (Audience u a M)
  stock {σ : Shop u} {k : σ.request.Package} :
    σ.Framed → σ.Funded r k → (σ.salon k).Stock r
  /- Automatic commissioning -/
  council {x : Poster u} {R} (g : Audience u a R) :
    x.Valid D → Retains R → Council x D g
  shelf {x : Poster u} {R} (g : Audience u a R)
      {σ : Shop u} {k : σ.request.Package} {v : S.FanMap} :
    x.Valid D → Retains R →
    σ.Framed → σ.Funded r k → v.front ⊆ σ.market → Shelf x D r c g σ k v
  /-- Even for a Desk not requiring a united voice. -/
  ticket {x : Poster u} {M} {v : Audience u a M} {b : Voice x v}
      {d : u.I} {I : Type} {U : UFrame I} {i : (b.q d).Pad U} :
    x.Valid D → Retains M →
    (b.q d).Licensed D → (b.q d).Rank i → ∃ s, (b.q d).Ticketed D r none i s
  /- Ordinary criteria -/
  fixed {x : Poster u} {M : T.Lock} {d : u.I} :
    x.Valid D → Sample (x.row a M d) x.face → Fixed M
  licensed {x : Poster u} {M} (v : Audience u a M) (d : u.I) :
    x.Valid D → Fixed M → ((v.user x d).q d).Licensed D
  united {x : Poster u} {M} (v : Audience u a M) :
    x.Valid D → Fixed M → ∃ z : Voice x v, z.United D
  /-- Even a single deck at any licensed appointment (any reference
  audience and voice). Does not require deck covering the pair,
  nor the Tray solution being the one used for booking. -/
  signal {x : Poster u} {M R} {g : Audience u a R} {z : Voice x g}
      {d : u.I} {I : Type} {U : UFrame I} {k : Deck U} {f n} :
    (z.q d).p.Viable → (z.q d).p.RankDeck f k n →
    Signal U M g n → Sample (x.row a M d) x.face

namespace Charter

variable {D : Daylight S} {r : Reservoir} {c : Census}
    {x : Poster u} {v : Audience u a M} {b : Voice x v} {d : u.I}

omit [Reamp] [Serre.Available] in
/-- Ordinary occupation at any Desk implies Sample. -/
lemma sample_of_licensed (h : (b.q d).Licensed D) :
    Sample (x.row a M d) x.face := by
  rw [x.row_eq v]
  exact h.viable.heard.sample

variable (C : Charter u a D r c) (ok : x.Valid D)
include C ok

lemma sample_iff_fixed : Sample (x.row a M d) x.face ↔ Fixed M :=
  let ⟨v⟩ := C.audience M
  ⟨C.fixed ok, fun h => sample_of_licensed (C.licensed v d ok h)⟩

lemma licensed_iff_sample :
    ((v.user x d).q d).Licensed D ↔ Sample (x.row a M d) x.face :=
  ⟨sample_of_licensed, fun h => C.licensed v d ok (C.fixed ok h)⟩

lemma united_iff_fixed :
    (∃ z : Voice x v, z.United D) ↔ Fixed M :=
  let ⟨d⟩ := u.nonempty
  ⟨fun ⟨_, h⟩ => C.fixed ok (sample_of_licensed (h d)), C.united v ok⟩

variable {g : Audience u a R} {z : Voice x g}
    {I : Type} {U : UFrame I} {k : Deck U}

/-- Proactive reference appointment at the desired card. -/
theorem receipt_card (hr : Retains R) (w : z.United D)
    (e : Card U) (hv : e.tempo.Valid)
    (lo : x.drop.pair.face ⊆ e.shape) (hi : e.shape ⊆ x.face) :
    ∃ n s, Receipt z D {e} n s := by
  obtain ⟨d⟩ := u.nonempty
  obtain ⟨n, h⟩ := (z.q d).has_rank (w d).viable hv e.name lo hi
  exact ⟨n, (C.council g ok hr).issue (d := d) w h⟩

/-- Ordinary input using the reference receipt; can now match to
this very receipt. -/
theorem licensed_of_signal {n s} (h : Receipt z D k n s)
    (p : Signal U M g n) :
    ((v.user x d).q d).Licensed D :=
  (C.licensed_iff_sample ok).mpr (C.signal (h.united d).viable (h.rank d) p)

end Charter
end OAI.NumberTheory.Langlands.LatticeModifications.Civic
