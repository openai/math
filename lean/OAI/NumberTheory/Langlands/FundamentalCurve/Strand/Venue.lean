module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-!
# Cells and venue of a single axis

Lengths and effective divisors on one axis (paper 2 `fc:axes:ap`,
`fc:axes:profile`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

section

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct G)

scoped instance : MeasurableSpace D.Pt := borel _

scoped instance : BorelSpace D.Pt := ⟨rfl⟩

end

/-- Writing `j` for the canonical realization of horizontal coherents. -/
abbrev realizer (L : T.Level) := (L.horiz false).realize

/-- A point on a noncompact orbit. -/
def Away (x : L.Pt) : Prop := ¬ IsCompact (MulAction.orbit L.Z x)

/-- Interval part of one orbit; used on noncompact orbits. -/
def strip (x : L.Pt) (a b : ℝ) : Set L.Pt :=
  (fun z : L.Z => z • x) '' {z | z.1.toAdd ∈ Ioo a b}

def SmallPair (a b : ℝ) : Prop := a < b ∧ b - a < 1/100

/-- Cell: a whole compact orbit, or open interval on a wandering orbit. -/
inductive Cell : Set L.Pt → Prop where
  | compact (x : L.CompactPt) : Cell (MulAction.orbit L.Z x.pt)
  | strip {x : L.Pt} (hx : Away x) {a b : ℝ} (hab : SmallPair a b) : Cell (strip x a b)

/-- The orbit measure, using the named origin if wandering. -/
def orbitLaw (x : L.Pt) : Measure L.Pt :=
  open Classical in
    if h : IsCompact (MulAction.orbit L.Z x) then
      let y : L.CompactPt := ⟨x,h⟩
      (L.compactLaw y.label).map (·.pt)
    else (TimeGroup.kappa L.K).map (fun z : L.Z => z • x)

/-- Borel measure: sum over orbits. -/
def eta (L : T.Level) : Measure L.Pt :=
  Measure.sum (fun i : range (MulAction.orbit L.Z : L.Pt → _) =>
    orbitLaw i.prop.choose)

structure OnOrbit (L : T.Level) : Prop where
  orbit (x : L.Pt) : (eta L).restrict (MulAction.orbit L.Z x) = orbitLaw x
  invariant (z : L.Z) : MeasurePreserving (z • ·) (eta L) (eta L)
  compact (x : L.CompactPt) : eta L (MulAction.orbit L.Z x.pt) = 1
  strip {x : L.Pt} (hx : Away x) (a b) :
    eta L (Strand.strip x a b) = ENNReal.ofReal (b - a)

/-- Choice of cell places and samples over points.
Only used for V cells. -/
structure Venue (L : T.Level) where
  spot : Set L.Pt → B.R.Place
  inlet (V : Set L.Pt) : (spot V).Eval → L.Pt
  base : L.Pt → Set L.Pt
  eye (x) : (spot (base x)).Eval

namespace Venue

variable (D : Venue L)

/-- Unnormalized evaluation law. -/
def law (V : Set L.Pt) :=
  ENNReal.ofReal (D.spot V).weight • (D.spot V).law

/-- Venue provides cell places with the correct weights and initial laws.
No distinction between different presentations of a cell. -/
structure Plays : Prop where
  compact (x : L.CompactPt) :
    D.spot (MulAction.orbit L.Z x.pt) = B.compact x.label
  weight {V} (h : Cell V) : ENNReal.ofReal (D.spot V).weight = eta L V
  tangent {V} (h : Cell V) (e) : (D.inlet V e).toPoint = L.tangent e
  cont {V} (h : Cell V) : Continuous (D.inlet V)
  onto {V} (h : Cell V) : range (D.inlet V) = closure V
  imageLaw {V} (h : Cell V) : (D.law V).map (D.inlet V) = (eta L).restrict V
  chosen (x) : Cell (D.base x)
  sample (x) : D.inlet (D.base x) (D.eye x) = x

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
