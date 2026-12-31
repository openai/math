module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Chart.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tariff

/-! Eligibility at each slot. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

variable (U : UFrame I) (L : Lamps M) (A : Finset ℕ)

structure Lane where
  node : Batch M.N → Prop
  port {p} : node p → Port U A p
  ok {p q : Batch M.N} : Tape M p q → Prop

variable {U L A} {p q : Batch M.N} {v w : Grain M.N}

-- Keep lamps external
structure Lane.Edge (s : Lane U (M := M) A) (L : Lamps M)
    (f : Tape M p q) : Prop where
  left : s.node p
  right : s.node q
  paid : (mealMap U L f).IsIso
  ok : s.ok f

open Tube in
theorem Lane.nodes {s : Lane U (M := M) A} {r : Road p q}
    (h : r.All (s.Edge L)) : r.Nodes s.node :=
  h.mono fun _ x => ⟨x.left,x.right⟩

omit [Serre.Available] in
theorem Tour.Nodes.weaken {X : Type} {E : X → X → Type} {x y : X} {r : Tour E x y} {S T}
    (h : r.Nodes S) (g : ∀ x, S x → T x) : r.Nodes T :=
  h.mono fun _ p => ⟨g _ p.1,g _ p.2⟩

namespace Tube

variable (a : Tube l H M) (d : Bool)

structure Canal extends a.Buoy where
  stationary : Lane a.U (M := M) A
  moving : T → Lane a.U (M := M) B
  chart : a.Chart
  cross (t) {p q u} {f : Tape M p q} : stationary.Edge a.lamps f →
    (moving t).node u → chart.Arc t (static d f u)
  along (t) {p q u} {g : Tape M p q} : stationary.node u →
    (moving t).Edge a.lamps g → chart.Arc t (dyn d u g)

namespace Canal
variable {a d} (c : a.Canal d)

abbrev manifest := c.chart.manifest
abbrev anchor := c.stationary
abbrev sails (v : Grain M.N) := ∀ᶠ t in l, (c.moving t).node (a.fare v t)

theorem pad (h : c.anchor.node p) (k : c.sails v) : a.Pad d p v :=
  c.toBuoy.pad d (c.anchor.port h) (k.mono fun t => (c.moving t).port)

theorem slide {r : Road p q} (h : r.All (c.anchor.Edge a.lamps)) (k : c.sails v)
    (adm : r.All fun f => a.Admits (toll f v)) :
    a.Slide d c.manifest r v where
  pad := h.mono fun _ x => ⟨c.pad x.left k, c.pad x.right k⟩
  admits := adm
  allows := h.mono fun _ x => k.mono fun t => c.cross t x

theorem surf {s : Tour (Shoot M) v w} (h : c.anchor.node p)
    (k : s.All fun g => ∀ᶠ t in l, (c.moving t).Edge a.lamps (a.tap g t))
    (adm : s.All fun g => a.Admits (haul p g)) :
    a.Surf d c.manifest p s where
  pad := k.mono fun _ x => ⟨c.pad h (x.mono fun _ => Lane.Edge.left),
    c.pad h (x.mono fun _ => Lane.Edge.right)⟩
  admits := adm
  allows := k.mono fun _ x => x.mono fun t => c.along t h

abbrev Runs {s} (k : Road a.stamp s) (v : Grain M.N) :=
  k.All fun f => ∀ᶠ t in l, (c.moving t).Edge a.lamps ((a.flick v).edge f t)

end Canal

abbrev Buoy.dial {a : Tube l H M} (b : a.Buoy) (s) : (a.dial s).Buoy :=
  ⟨b.A, b.B, b.harbor, b.bright⟩

namespace Canal.Runs
variable {a d} {c : a.Canal d} {s : Batch M.N} {k : Road a.stamp s}
variable (h : c.Runs k v)
include h

theorem nodes : k.Nodes fun s => ∀ᶠ t in l, (c.moving t).node ((a.dial s).fare v t) :=
  h.mono fun _ x => ⟨x.mono fun _ => Lane.Edge.left, x.mono fun _ => Lane.Edge.right⟩

theorem rolls : k.Nodes fun s => (c.toBuoy.dial s).Rolls v :=
  h.nodes.weaken fun _ x => x.mono fun t => (c.moving t).port

theorem sails : c.sails v := h.nodes.ends.1

theorem warm : a.Warm k (a.flick v) := h.mono fun _ x => x.mono fun _ => Lane.Edge.paid

theorem plug : a.Plug k v where
  ok := h.rolls.weaken fun s => (c.toBuoy.dial s).ok
  valid := h.warm.mono fun _ => a.send_iso _

theorem bolt (q₀ : c.anchor.node q) : a.Bolt d c.manifest k q v where
  pad := h.rolls.weaken fun s => (c.toBuoy.dial s).pad d (c.anchor.port q₀)
  allows := h.mono fun _ x => x.mono fun t => c.along t q₀

theorem raise {r : Road p q} (hr : r.All (c.anchor.Edge a.lamps))
    (adm : r.All fun f => a.Admits (toll f v)) :
    a.Raise d c.manifest k r v where
  slide := c.slide hr h.sails adm
  bolt := h.bolt (Lane.nodes hr).ends.2

