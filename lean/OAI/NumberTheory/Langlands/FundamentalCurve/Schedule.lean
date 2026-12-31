module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsTicket
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Thin

/-!
# The schedule of the loci on spectra

O14:window, O15:orbits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level Set

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {W : WireClass B.R} {U : B.R.wires.Sub} (D : Carriage T W U)

namespace Carriage

/-- The saturation of the full orbit. When H is normal, this will be
the orbit of D.act. -/
def span (x : W.spec U) : Set (W.spec U) :=
  {y | ∃ a : T.D.Spec, D.q a = x ∧ ∃ z : T.Z, D.q (T.D.actPoint z a) = y}

/-- The flow on the spectrum. -/
def flow (t : ℝ) (x : W.spec U) : W.spec U := D.act (Multiplicative.ofAdd t, 1) x

structure Schedule : Prop extends D.Ticket where
  /-- Also a rational-level carriage with these wires. -/
  scalar : Rides T W B.D.sub ⊤
  escape : ∃ x, W.Wandering U x

  /-- Each locus (always nonempty) is a single span. -/
  span_locus {v x} : x ∈ W.locus U v → D.span x = W.locus U v
  compact_locus (v) : IsCompact (W.locus U v)
  span_open {x} : ¬ x.IsGeneric → IsOpen (D.span x)
  span_wandering {x} : W.Wandering U x → ¬ IsCompact (D.span x)

  /-- Explicit preimage. -/
  span_q (x y) : D.q y ∈ D.span (D.q x) ↔ ∃ z, T.D.actPoint z x = y

  -- Whole action, when H normal.
  act_avail : D.H.Normal → ∀ z, W.Available T U z
  span_eq : D.H.Normal → ∀ x, D.span x = range (D.act · x)
  act_one (x) : D.act 1 x = x
  act_mul : D.H.Normal → ∀ z w x, D.act (z*w) x = D.act z (D.act w x)
  act_cont : D.H.Normal → Continuous (Function.uncurry D.act)
  act_open : D.H.Normal → ∀ {x}, ¬ x.IsGeneric → IsOpenMap (D.act · x)
  /-- Projected stabilizer = stabilizer. -/
  stab : D.H.Normal → ∀ z x, D.act z (D.q x) = D.q x ↔
    ∃ g ∈ D.H, T.D.actPoint ((1,g)*z) x = x
  stab_wandering : D.H.Normal → ∀ {x}, W.Wandering U x →
    ∀ z, D.act z x = x ↔ z.1 = 1 ∧ z.2 ∈ D.H

  -- Time action, and its open orbits when H open.
  time_avail (t) : W.Available T U (t,1)
  flow_add (t s x) : D.flow (t+s) x = D.flow t (D.flow s x)
  flow_cont : Continuous (Function.uncurry D.flow)
  flow_open : IsOpen (D.H : Set T.K) →
    ∀ {x}, ¬ x.IsGeneric → IsOpenMap (D.flow · x)
  flow_wandering {x} : W.Wandering U x → ∀ t, D.flow t x = x ↔ t = 0

variable {W' : WireClass B.R} {U' : B.R.wires.Sub} (D' : Carriage T W' U')
    (hW : W.Within W') (h : U ≤ U')

/-- Connecting two systems whose inputs include into each other;
includes transition to rational as the most basic example. -/
structure Connections : Prop where
  /-- At least one inclusion of the horizontal categories. -/
  inclusion : ∃ i, hW.Includes h i
  /-- Restriction of points is the evident one. Thus it is a continuous
  open surjection, span- and locus-reflecting. -/
  commute {i} : hW.Includes h i → ∀ x, (D'.q x).restrict i.toMap = D.q x
  length {i} : hW.Includes h i → ∀ {x v}, x ∈ W'.locus U' v →
    ∀ X s, W'.length U' v x (i.c X) s = W.length U v (x.restrict i.toMap) X s

end Carriage

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]

/-- How to read translations at the level itself (possibly skew).
The cut action (and thus also horizontal category action) via f z
is exactly the z action of the carriage. Thus in particular D.act
descends to the group at the level, with orbit projection open
(since f surjective, upstairs projection open). Similarly for
fixed systems, including the flow in finite-group case. -/
structure LiftSchedule (m : PrimeMotion B.P G) (f : T.Z →ₜ* TimeGroup G) : Prop where
  routes : HasRoutes T m (TimeGroup.compactPart f)
  cuts {X} (p : B.R.wires.pred X) : m.D.sub.mem p →
    ∀ z, m.D.eval (f z) p = T.D.eval z p
  roll (W : WireClass B.R) (z) :
    W.Rolls T m.D.sub z (W.translate m.D false (f z))
  fixed [Finite G] (W : WireClass B.R) {J D} (h : FixedStructure m J D)
    (z : Pure) :
    W.Rolls T D.sub (z.1,1) (W.translate D false z)

variable (T)

structure Timetable : Prop where
  schedule {W : _} {U : _} {D : Carriage T W U} : D.Ready → D.Schedule
  connect {W : _} {U : _} {D : Carriage T W U} {W' U'} {D' : Carriage T W' U'} :
    D.Ready → D'.Ready → ∀ hW h, D.Connections D' hW h
  lift {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G} :
    m.IsLevel → T.Proj m f → LiftSchedule m f

class HaveTimetable : Prop extends HaveRails where
  timetable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid] : Timetable T

end OAI.NumberTheory.Langlands.FundamentalCurve
