module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Trip
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw

/-!
# Using Reactor for the ordinary layer

* `Heater`: for any Table, one-row test (even microscopic)
  characterizes existence of valuable permits, even asking for
  one with prescribed offset. Note: even though we work
  with a *single* horizontal agenda for all these drivers,
  approval is per driver (no one event of success).
* How this procures ordinary positive inputs at the Theater.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Reactor Legation
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {T : Tower W.B} [T.ProductLaws]

namespace Billet.Lineup
open Civic

variable {I : Type}

/-- Earn a valuable permit, even with prescribed offset. -/
def Earns (L : Lineup W I) (h : Face) (X : Col → S.clock.Color)
    (r : S.Leg → ℝ) : Prop :=
  ∃ ask, (⟨ask, r⟩ : Permit L).Valuable h X

lemma Knot.earns {L : Lineup W I} {h X} (k : L.Knot h X) (r) : L.Earns h X r := by
  obtain ⟨a, ka⟩ := k
  refine ⟨⟨a, _⟩, fun d => ka d (Schedule.prefab r X) r fun i _ =>
    Slam.relative_displacement r (X i)⟩

end Billet.Lineup

namespace Perigone
open Basin

variable {I : Type} (z : Table W T I) (s : Style S)
  (ready : ∀ d, s.Ready (z.entry d).l) (h : Face) (X : Col → S.clock.Color)

/-- Goal for the stellar table in direct short geometry on a good day. -/
structure Heater : Prop where
  fixed : ∀ d, Sample (row z.watch z.level (z.entry d) s X) h → Fixed z.level
  knot : Fixed z.level → (z.walk s ready).Knot h X
  hydra : Fixed z.level → Hydra ((z.walk s ready).pack h X).row h

namespace Heater

variable {z s ready h X} (p : Heater z s ready h X)
include p

lemma heard_iff_fixed (d : I) :
    Heard (row z.watch z.level (z.entry d) s X) h ↔ Fixed z.level :=
  ⟨fun t => p.fixed d t.sample, fun t =>
    let ⟨_, v⟩ := (p.knot t).earns 0
    v.heard d⟩

lemma sample_iff_fixed (d : I) :
    Sample (row z.watch z.level (z.entry d) s X) h ↔ Fixed z.level :=
  ⟨p.fixed d, fun t => ((p.heard_iff_fixed d).mpr t).sample⟩

lemma earns_iff_fixed [Nonempty I] (r) :
    (z.walk s ready).Earns h X r ↔ Fixed z.level :=
  let ⟨d⟩ := ‹Nonempty I›
  ⟨fun ⟨_, v⟩ => (p.heard_iff_fixed d).mp (v.heard d), fun t => (p.knot t).earns r⟩

end Heater

end Perigone

namespace Civic

variable {u : Theater W} [Absorption T.K]
    {a : Dusk.Watch W T} {M : T.Lock}

namespace Audience

variable (v : Audience u a M)

/-- Our Table; its walk is our lineup. -/
abbrev table : Basin.Table W T u.I :=
  ⟨a, u.entry T, M, v.dress⟩

omit [VelocityKit] in
lemma lineup_table :
    v.lineup = v.table.walk u.s (u.entry_ready T) :=
  v.lineup_eq

abbrev Heater (x : Poster u) : Prop :=
  Perigone.Heater v.table u.s (u.entry_ready T) x.face x.slate.X

variable {v} {x : Poster u} {D : Daylight S}

lemma Heater.united (p : v.Heater x) (ok : x.Valid D) (t : Fixed M) :
    ∃ z : Voice x v, z.United D := by
  have earn : v.lineup.Earns x.face x.slate.X x.offset := by
    rw [v.lineup_table]
    exact (p.knot t).earns x.offset
  obtain ⟨ask, h⟩ := earn
  exact ⟨⟨ask⟩, fun d => ⟨ok.safe, ok.covers, h d, M.unary_attained⟩⟩

lemma Heater.licensed [Diplomatic W] (p : v.Heater x)
    (d) (ok : x.Valid D) (t : Fixed M) :
    ((v.user x d).q d).Licensed D := by
  have sector : Hydra (v.lineup.pack x.face x.slate.X).row x.face := by
    rw [v.lineup_table]
    exact p.hydra t
  rw [v.user_q]
  exact Dais.Host.licensed ok.safe ok.covers M.unary_attained (sector.restrict (fun _ => d))

end Audience
end Civic
end OAI.NumberTheory.Langlands.LatticeModifications
