module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.EllipticPair

/-!
# §G6: Extending a path (*Arithmetic estimates*)

Statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open scoped ENNReal

/-! ## Path notation -/

/-- Step on the integer line or part of it. -/
def stride {s : Set ℤ} (i j : s) : Prop := (j : ℤ) = (i : ℤ) + 1

structure Runway where
  s : Set ℤ
  conn : s.OrdConnected
  zero : 0 ∈ s
  one : 1 ∈ s

/-- Ladder graph. For a line graph with its stride,
this is two copies, plus a directed rung at each vertex. -/
def rung {V : Type} (r : V → V → Prop) (v w : V × Bool) : Prop :=
  (r v.1 w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ v.2 = false ∧ w.2 = true)

/-! ## Interleaving gap for slow nodes -/

section

variable [Digit] {α : Type} {B : Batch α}

namespace Oven

variable (o : Oven B)

/-- Supremum of the actual ultralimits in ℝ≥0∞ of shifted directed defects
in macroscopic units; not the Ht-valued versions. -/
def gap (x y : Stick B) : ℝ≥0∞ :=
  ⨆ s : ℝ, ⨆ (_ : 0 < s),
    limUnder B.U (fun i => (x i).Ds s (y i) / ENNReal.ofReal (o.r i))

/-- Extended pseudodistance on slow nodes. -/
def gapDist (x y : Stick B) : ℝ≥0∞ := o.gap x y + o.gap y x

variable [B.VanishingBatch]

/-- Kept as a representative for 𝒫. -/
structure Kept (x : Stick B) : Prop extends Slow o x where
  near : o.gapDist x (o.pinch (wick B)) < ∞

structure Interleaving (a : Activation B) : Prop where
  faithful {x : Stick B} (hx : o.Slow x) : x.Good
  vanish {x : Stick B} (hx : o.Slow x) : o.gap x x = 0
  triangle {x y z : Stick B} (hx : o.Slow x) (hy : o.Slow y) (hz : o.Slow z) :
    o.gap x z ≤ o.gap x y + o.gap y z
  distance {x y : Stick B} (hx : o.Slow x) (hy : o.Slow y) (h : o.Together x y) :
    o.gapDist x y = 0
  marker : o.Kept (o.pinch (wick B))
  seed₁ : o.Kept (o.seed a).1
  seed₂ : o.Kept (o.seed a).2

end Oven

/-! ## Space 𝒫 -/

/-- Data for 𝒫, the projection from representatives, and
the descended operation ℛ on pairs there. -/
structure Cabin (o : Oven B) where
  P : Type 1
  [metric : MetricSpace P]
  /-- The projection (arbitrarily extended to nonrepresentatives). -/
  send : Stick B → P
  step : P × P → P × P

attribute [instance] Cabin.metric

namespace Cabin
variable {o : Oven B} [B.VanishingBatch] (p : Cabin o)

/-- Exactly 𝒫: a metric space with quotienting map
exhibiting the specified distances and hitting every point. -/
structure Exact : Prop where
  dist {x y : Stick B} (hx : o.Kept x) (hy : o.Kept y) :
    edist (p.send x) (p.send y) = o.gapDist x y
  onto (v : p.P) : ∃ x : Stick B, o.Kept x ∧ p.send x = v
  map {x y : Stick B} (hx : o.Kept x) (hy : o.Kept y) :
    let z := o.R (x,y)
    o.Kept z.1 ∧ o.Kept z.2 ∧ p.step (p.send x, p.send y) = (p.send z.1, p.send z.2)

/-- The point pair S (ordered endpoints −,+). -/
def seed (a : Activation B) : p.P × p.P :=
  (p.send (o.seed a).1, p.send (o.seed a).2)

/-- Anchored at S, in positions 0–1 by convention. -/
def Anchored (a : Activation B) (I : Runway) (x : I.s → p.P) : Prop :=
  (x ⟨0,I.zero⟩, x ⟨1,I.one⟩) = p.seed a

variable (g : PairGauge) {V : Type}

/-- Realization of a graph given by its directed edge relation. -/
structure Realizes (r : V → V → Prop) (x : V → Stick B) (v : V → p.P) : Prop where
  kept (j : V) : o.Kept (x j)
  send (j : V) : p.send (x j) = v j
  cost {j k : V} (e : r j k) : g.LowCost o.K (x j) (x k)

/-- Simultaneous realizability. -/
def Realizable (r : V → V → Prop) (v : V → p.P) : Prop :=
  ∃ x, p.Realizes g r x v

/-- Realizability of one directed edge. -/
def Edge (u v : p.P) : Prop :=
  p.Realizable g (fun j k => j = false ∧ k = true) (fun j => cond j v u)

/-- Values on a ladder. -/
def join (u v : V → p.P) (jk : V × Bool) : p.P :=
  let pair := p.step (u jk.1, v jk.1)
  cond jk.2 pair.2 pair.1

/-- Lemma G.7 and the ladder assertion. -/
structure Paths (a : Activation B) : Prop where
  complete : CompleteSpace p.P
  closed {V : Type} [Finite V] (r : V → V → Prop) :
    IsClosed {x | p.Realizable g r x}
  isometry {x y x' y' : p.P} (h : p.Edge g x y) (h' : p.Edge g x' y') :
    dist x x' = dist y y'
  fixes : p.step (p.seed a) = p.seed a
  horizontal (x : p.P × p.P) :
    p.Edge g (p.step x).1 (p.step x).2
  lipschitz₁ (x y : p.P × p.P) :
    dist (p.step x).1 (p.step y).1 ≤ (dist x.1 y.1 + dist x.2 y.2) / 2
  lipschitz₂ (x y : p.P × p.P) :
    dist (p.step x).2 (p.step y).2 ≤ (dist x.1 y.1 + dist x.2 y.2) / 2
  lift {V : Type} {r : V → V → Prop} {x y : V → Stick B} {u v : V → p.P}
      (hu : p.Realizes g r x u) (hv : p.Realizes g r y v) :
    p.Realizes g (rung r)
      (fun i => let z := o.R (x i.1, y i.1); cond i.2 z.2 z.1)
      (p.join u v)
  ladder {V : Type} {r : V → V → Prop} {u v : V → p.P}
      (hu : p.Realizable g r u) (hv : p.Realizable g r v) :
    p.Realizable g (rung r) (p.join u v)

/-- Path extension (both directions). Strong form: a bi-infinite path
through S with every restriction realizable (thus also the entire path),
extending every anchored path in 𝒫-values, hence arbitrarily long
extensions of every such path. -/
structure Spine (a : Activation B) (z : ℤ → p.P) : Prop where
  anchor : (z 0, z 1) = p.seed a
  paths (s : Set ℤ) : p.Realizable g stride (fun i : s => z i)
  through (I : Runway) (x : I.s → p.P) (hx : p.Realizable g stride x)
      (ha : p.Anchored a I x) :
    ∀ i : I.s, z i = x i
  consistent (j : ℤ) :
    p.step (z j, z (j+1)) = (z j, z (j+1))

end Cabin

/-! ## Slice -/

structure Core where
  t : Therm
  lower : 0 < t.l
  width : t.l < t.u
  upper : t.u < 1
  lowFirst : Bool

/-- Slice to the interior interval. Use either slicing convention (cut at
lower endpoint first or upper endpoint first), fixed through the path. -/
def Core.slice (c : Core) (x : Stick B) : ComplexBandFamily B c.t Unit :=
  fun i =>
    let l : Therm.unit.Span := ⟨c.t.l, c.lower.le, (c.width.trans c.upper).le⟩
    let u : Therm.unit.Span := ⟨c.t.u, (c.lower.trans c.width).le, c.upper.le⟩
    if c.lowFirst then
      ((x i).sliceHigh l).sliceLow (t := Therm.unit.top l) ⟨c.t.u, c.width.le, c.upper.le⟩
    else
      ((x i).sliceLow u).sliceHigh (t := Therm.unit.bottom u) ⟨c.t.l, c.lower.le, c.width.le⟩

variable [Arena.Facts]

def Interleaves (x y : Stick B) : Prop :=
  ∀ s : ℝ, 0 < s → x.obj.Dshift s y.obj = 0 ∧ y.obj.Dshift s x.obj = 0

namespace Oven
variable (o : Oven B) (g : PairGauge) (a : Activation B)

/-- Slice conclusions. -/
structure Slices (I : Runway) (t : Therm) (x : I.s → ComplexBandFamily B t Unit) : Prop where
  good (j : I.s) : (x j).Good
  domain (j k : I.s) (i : α) :
    Vec.Arc (x j i) (x k i)
  costs {j k : I.s} (e : stride j k) :
    g.LowCost o.K (x j) (x k)
  minus : (x ⟨0,I.zero⟩).obj = (a.minus t).obj
  plus : (x ⟨1,I.one⟩).obj = (a.plus t).obj
  shifted {j k j' k' : I.s} (e : stride j k) (e' : stride j' k') (s : ℝ) (hs : 0 ≤ s) :
    ((x j).obj.Dshift s (x k).obj = (x j').obj.Dshift s (x k').obj) ∧
    ((x k).obj.Dshift s (x j).obj = (x k').obj.Dshift s (x j').obj)
  span {j k : I.s} (e : stride j k) :
    (x j).obj.D (x k).obj = algebraMap ℝ _ t.width ∧
    (x k).obj.D (x j).obj = algebraMap ℝ _ t.width ∧
    (x j).obj.sq (x k).obj = algebraMap ℝ _ (2 * t.width ^ 2 : ℝ)
  reversal (j k : I.s) (h : (k : ℤ) = 1 - j) :
    (x j).obj.conj = (x k).obj

end Oven

namespace Cabin
variable [B.VanishingBatch] {o : Oven B}

/-- Slice claim applies to any path anchored at S with any realizing representatives. -/
def OnPaths (p : Cabin o) (g : PairGauge) (a : Activation B) : Prop :=
  ∀ (I : Runway) (v : I.s → p.P) (x : I.s → Stick B),
    p.Realizes g stride x v → p.Anchored a I v →
    (Interleaves (x ⟨0,I.zero⟩) (a.minus _) ∧ Interleaves (x ⟨1,I.one⟩) (a.plus _)) ∧
    ∀ c : Core, o.Slices g a I c.t (c.slice ∘ x)

end Cabin

end

open Vec

/-- §G6 including Lemma G.7. -/
class FlightClaim : Prop where
  [facts : Arena.Facts]
  meter [Digit] : Matches gauge
  fly [Digit] {g : PairGauge} (hg : Matches g)
      {d : Therm → Bond} {α : Type} (B : Batch α)
      [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      (o : Oven B)
      (a : Activation B) (ha : a.TracedActivation o.K d)
      (r : SurfaceMetric.LevelThreeModel) (hc : a.Theta o.K r.p) (hb : o.Starts a) :
    o.Interleaving a ∧ ∃ p : Cabin o,
      p.Exact ∧ p.Paths g a ∧ (∃ z, p.Spine g a z) ∧ p.OnPaths g a
  velocity [Digit] (C : ℝ) :
    ∃ rate : ℕ → ℝ, ∀ {α : Type} (B : Batch α) [B.VanishingBatch]
      (o : Oven B) (_ : B.Trace o.K) (_ : o.C = C)
      {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Stick B),
      (∀ j, o.Slow (x j)) →
      ∀ (c : Core) (i : α), OrbitBound (StateSpace.cfamily fun j => c.slice (x j) i)
        (Real.exp (rate (Fintype.card ι) * o.k i))

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
