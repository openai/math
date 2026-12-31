module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorPort
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Glaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

/-!
# Issuing fractions along a tour

This file is the existence/characterization API.

An open tour is between actors meeting their chart conditions,
with a license: a valid wind respecting supports and reading the
two chart fingerprints. The day-issued fractions on every accepted
preparation form a stable coil. Its lens recognizes exactly the
tour-wind active junction via clasp tinting. It synchronizes
bills and grade coordinates. In particular fractions can be
recognized simply through ranges in global wires.

`Tour.day` is total; `TicketKit` gives `Tour.Open.printed`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply PIT Emission Filter

namespace Costume.Tour

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) (U : UFrame I)

/-- Condition for issuing the day. -/
structure Open : Prop extends g.License U where
  on : E.On
  shine : ∃ ζ, x.Shiny ζ ∧ ∀ᶠ i in U.f, (y i).Shiny ζ

/-- Synchronization on ranges. -/
abbrev Follows {X Y : K} (f : x.Msg X Y) (f' : ∀ i, (y i).Msg X Y) :=
  g.wind.Tracks Y (x.range v f) (fun i => (y i).range (w i) (f' i))

variable [Serre.Available.{0}]
variable {U}
variable {a : S.Record} {b : T.Records}

/-- Extra feet API to recognize also on spine wires. -/
structure Reading (F : Foot ((x.year v).rod a) U ((y.years w).rod b)) where
  core : F.lens.From g.s.inc g.wind.along
  square (X) : F.lens.Pas (core.cross (g.s.core X)) (F.src.cross X)
    (g.s.through.app X).hom (fun i => ((g.wind.align i).app X).hom)
  rel_iff (X p q) :
    g.wind.blow.rel ((g.s.port v).tag p) (fun i => (g.wind.sees i).tag (q i)) ↔
      (F.lens.clasp (core.cross X)).Tints p q

structure Ticket (F : Foot ((x.year v).rod a) U ((y.years w).rod b)) : Prop where
  admits : g.Admits U a b
  one : F.lens.r = 1
  closed : F.lens.Closed
  spine : Nonempty (g.Reading F)
  free (d) : (∀ᶠ i in U.f, (y i).B.S.Bank (d i)) → F.lens.Issues₂ ⊥ d
  issues₂ {r d} :
    g.wind.Guards U r d → (∀ᶠ i in U.f, (y i).B.S.Bank (d i)) → F.lens.Issues₂ r d
  tracks_iff (X p q) :
    g.wind.Tracks X p q ↔ (F.lens.clasp (F.src.cross X)).Tints p q
  bill {A : Tokens} : A ⊆ a.tray.kit.tokens → A.Plain →
    F.lens.Pas (F.src.cross (E.currency a.tray A)) (F.grade.v (deg A))
      (x.bill a A) (fun i => (y i).billAt (b i) a.tray A)
  deposit (u) : F.lens.Pas (F.grade.v u) (F.src.cross (E.collect a.tray u))
    (x.deposit a a.tray u) (fun i => (y i).deposit (b i) a.tray u)
  withdraw (u) : F.lens.Pas (F.src.cross (E.collect a.tray u)) (F.grade.v u)
    (x.withdraw a a.tray u) (fun i => (y i).withdraw (b i) a.tray u)
  sail_iff (c d f p h) :
    F.Sail c d f p h ↔ g.Follows
      (x.pair (aid _) (x.lift a a.tray c d f))
      (fun i => (y i).pair (p i) ((y i).lift (b i) a.tray c d (h i)))
  rel_iff (X Y f f') :
    F.lens.Rel (F.src.cross X) (F.src.cross Y) f f' ↔
      g.Follows (x.pair (aid _) f) (fun i => (y i).pair (aid _) (f' i))
  peg_iff (c f p h) :
    F.Peg c f p h ↔ g.Follows (x.pair (aid _) f) (fun i => (y i).pair (p i) (h i))
  pair {c d f p q h j} :
    F.Peg c q p j → F.Sail c d f p h → g.Follows
      (x.pair q (x.lift a a.tray c d f))
      (fun i => (y i).pair (j i) ((y i).lift (b i) a.tray c d (h i)))

structure ValidDay (c : Coinage (x.year v) U (y.years w)) : Prop where
  stable : (Coil.mk g.reel c).Stable
  replicates : c.Replicates (x.buttons v) (y.buttons w)
  ticket (a b h) : g.Ticket (c.foot a b h)

variable (U)

open scoped Classical in
def day : Coinage (x.year v) U (y.years w) :=
  if h : ∃ c, g.ValidDay (U := U) c then h.choose else default

def coil : Coil (x.year v) U (y.years w) := ⟨g.reel, g.day U⟩

abbrev Printed := g.ValidDay (g.day U)

variable {g U}

theorem printed_of_exists (h : ∃ c, g.ValidDay (U := U) c) : g.Printed U := by
  unfold Printed day
  rw [dite_eq_left h]
  exact h.choose_spec

theorem ValidDay.accepts_iff {c} (h : g.ValidDay (U := U) c) :
    c.accepts a b ↔ g.Admits U a b :=
  ⟨fun e => (h.ticket a b e).admits,
    fun e => h.stable.accepts a b e.sound e.reaches e.runs⟩

end Costume.Tour

open Costume

class TicketKit : Prop where
  issue [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
    {x : Costume E S} {v : x.View} {y : Yearly E T} {w : ∀ i, (y i).View}
    (g : x.Tour v y w) (U : UFrame I) :
    g.Open U → g.Printed U

theorem Costume.Tour.Open.printed [TicketKit] [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
    {x : Costume E S} {v : x.View} {y : Yearly E T} {w : ∀ i, (y i).View}
    {g : x.Tour v y w} {U : UFrame I}
    (h : g.Open U) : g.Printed U :=
  TicketKit.issue g U h

end OAI.NumberTheory.Langlands.LatticeModifications
