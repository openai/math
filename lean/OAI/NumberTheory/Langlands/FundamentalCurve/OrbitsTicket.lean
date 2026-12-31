module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rides
public import OAI.NumberTheory.Langlands.FundamentalCurve.RailPP
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length

/-! Further conclusions for Ready carriages. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (W : WireClass B.R)
    (U : B.R.wires.Sub)

def WireClass.localLength (v : Option Nat.Primes) (X : (W.journal U).R.C) : ℝ :=
  (B.compact v).total ((W.journal U).realize.c X)

def WireClass.orbitMeasure [MeasurableSpace (W.spec U)] (v : Option Nat.Primes) :
    Measure (W.spec U) :=
  mapOrZero (W.entry U v) (B.compact v).law

def WireClass.Wandering (x : W.spec U) : Prop :=
  ¬ x.IsGeneric ∧ ∀ v, x ∉ W.locus U v

namespace Carriage

variable {W U} (D : Carriage T W U)

variable {D} in
theorem Laws.orbitMeasure_eq_map (l : D.Laws)
    [MeasurableSpace (W.spec U)] [BorelSpace (W.spec U)] (v) :
    W.orbitMeasure U v = (B.compact v).law.map (W.entry U v) :=
  mapOrZero_eq_map (l.cont_entry v).aemeasurable

/-- Descendant windows theorem body. -/
structure Ticket : Prop extends D.Laws where
  trials : D.Trials
  open_q : IsOpenMap D.q
  available (z : T.Z) :
    (∀ g ∈ D.H, z.2 * g * z.2⁻¹ ∈ D.H) → W.Available T U z
  distinct {x v w} : x ∈ W.locus U v → x ∈ W.locus U w → v = w
  vanish {x} (hx : W.Wandering U x) (X : (W.journal U).R.C) [IsTorsion X] :
    (W.journal U).R.deg X = ∑' v, W.localLength U v X → x X = 0
  probability [MeasurableSpace (W.spec U)] [BorelSpace (W.spec U)] (v) :
    IsProbabilityMeasure (W.orbitMeasure U v)
  inv [MeasurableSpace (W.spec U)] [BorelSpace (W.spec U)] (v) {z} :
    W.Available T U z →
      (W.orbitMeasure U v).map (D.act z) = W.orbitMeasure U v

end Carriage

class HaveRails : Prop extends HavePaid where
  ticket {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
      {W : WireClass B.R} {U} {D : Carriage T W U} :
    D.Ready → D.Ticket
  routes {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G} :
    m.IsLevel → T.Proj m f → HasRoutes T m (TimeGroup.compactPart f)

end OAI.NumberTheory.Langlands.FundamentalCurve
