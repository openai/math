module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
Horizontal economic entryway (single slots).

A quake has physical strings (with their labels) seen in pairs.
This file places a quake into a wall model and at the same time a
wage province. `Forecourt` records both, with exact points (Calls)
on the model for every pair of physical strings. It is used to
express fee measurement identities a *point* at a time.

In a sound forecourt the province is honest, and admits activation
(the legend patch opens) in every venue displaying the quake.

A stage at such a forecourt adds model price data on a palette (a face).
This price data, called a chart book, is indexed by rigs, and a priori
valid only on "okay" rigs. The stage also has a provincial price reading.
When the stage casts, the charts and readings are economically viable,
and, especially:

* For **every** economic price measurement at one of the pairs,
  the province reading equals the fee measured at the forecourt Call,
  rig by rig (`run`).

We also provide a precise fit condition of such a stage to a given
terrain and displayed slot. This includes literal agreement on the linear
width (paint). These conditions together are called `Active`.

These definitions are just interfaces. There is no existence asserted here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply

structure Forecourt (l : S.Scope p) where
  q : l.Quake
  form : Shape (l.roster Unit)
  A : Ordnance form
  P : Province l
  call : q.Pair → A.Call

namespace Forecourt

variable {l : S.Scope p} (b : Forecourt l)

structure Sound (R : Legend.Patch l) : Prop where
  honest : b.P.Honest
  inside : b.P.inside b.q
  magic {y} (j : ℕ) (v : Venue l y) :
    v.quake j = b.q → R.OpenAt (b.P.legend y j) v
  available (x) : (b.call x).Available

structure Stage (f : Face) where
  book : b.A.ChartBook f
  price (X) : b.P.O.Prices (book.q X)

namespace Stage

variable {b} {f : Face} (s : b.Stage f)

structure Casts : Prop where
  healthy {X} : s.book.ok X → (s.book.q X).Healthy
  tiler {X} : s.book.ok X → (s.price X).Tiler
  run {X} : s.book.ok X →
    ∀ x d, (b.call x).run X d = (s.price X).read d (b.P.site _ x)

variable {y : ℕ → S.QuakeShape}

structure Sets (t : Terrain l y) (j : ℕ) : Prop where
  slots : f.slots = {j}
  eq : t.venue.quake j = b.q
  paint (X) : (s.price X).pigment = t.sched.paint f

structure Active (R : Legend.Patch l) (t : Terrain l y) (j : ℕ) : Prop
    extends b.Sound R, s.Casts, s.Sets t j

end Stage
end Forecourt
end OAI.NumberTheory.Langlands.LatticeModifications
