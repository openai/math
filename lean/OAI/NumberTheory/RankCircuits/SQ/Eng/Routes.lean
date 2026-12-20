/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Eng.Board

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Board

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} {k : Setup z} {I : Type} {Q : Board z I}


/-- Nonnegative polar reward in squared-distance units.
`A B` are baseline flags and `S T` ideal flags. -/
def polar {g : Scale} {D : Arena g} {V : D.Obj} (d e : g.R) (A B S T : V.Pt) : g.R :=
  let U := S.shift (-d)
  let W := T.shift (-e)
  max 0 (((A.d U)^2 + (B.d W)^2 - (U.d W)^2) / 2 - 2*(d+e)*A.d₁ B)

@[legal] theorem legal_polar {g : Scale} (D : Arena g) :
    Legal (@polar g D) := by unfold polar; legal

/-- One route (may have no arcs). -/
structure Edge (Q : Board z I) (k : Setup z) where
  low : I
  high : I
  p : HPrime
  n : ℕˢ
  limited : p.num ≼ 1
  has : z.Has p
  coat : k.coat p = .canon
  ne : p ≠ k.p₀
  lowLive : z.Live (Q.s low)
  highLive : z.Live (Q.s high)
  Arc : NSA.Obj.{0}
  small : k.g.Small Arc
  lo : Arc → Slot
  hi : Arc → Slot
  legal_lo : Legal lo
  legal_hi : Legal hi
  sub_lo (r) : (lo r).RadSub (Q.s low)
  sub_hi (r) : (hi r).RadSub (Q.s high)
  pair (r) : z.Pairing (lo r) (hi r) p n
  disjoint : Pairwise fun r r' => (lo r).Apart (lo r')

namespace Edge

variable (e : Q.Edge k)

instance small_G : z.G.Small e.Arc := e.small.mono (by trop only)

attribute [legal] legal_lo legal_hi


abbrev node (r : e.Arc) := z.Lens (e.lo r) (e.hi r) e.p

@[legal] theorem legal_node : Legal e.node := by unfold node; legal


abbrev readLow (r) : CutMap (z.X (Q.s e.low)) (e.node r) :=
  z.loCut (e.pair r) e.lowLive (e.sub_lo r).le

abbrev readHigh (r) : CutMap (z.X (Q.s e.high)) (e.node r) :=
  z.hiCut (e.pair r) e.highLive (e.sub_hi r).le

@[legal] theorem legal_readLow : Legal e.readLow := by unfold readLow; legal
@[legal] theorem legal_readHigh : Legal e.readHigh := by unfold readHigh; legal

/-- Reward per unit dimension. -/
def rate (y L : Q.Flags) (r : e.Arc) :=
  polar (z.G.res (Q.d e.low)) (z.G.res (Q.d e.high))
    ((e.readLow r).map (y e.low)).unitPt ((e.readHigh r).map (y e.high)).unitPt
    ((e.readLow r).map (L e.low)).unitPt ((e.readHigh r).map (L e.high)).unitPt

@[legal] theorem legal_rate (y L : Q.Flags) : Legal (e.rate y L) := by unfold rate; legal

def reward (y L : Q.Flags) :=
  z.G.res (Q.α e.low * Q.α e.high) * Scale.sum fun r => (e.node r).dim * e.rate y L r

end Edge

/-- Route compatibility. At each prime, a slot operates only in
one direction (low/high), and with one gap exponent. -/
structure Routes (Q : Board z I) (k : Setup z) (E : Type) where
  edge : E → Q.Edge k
  injective : Function.Injective fun i =>
    ((edge i).p, (edge i).n, (edge i).low, (edge i).high)
  compatible (i j) : (edge i).p = (edge j).p →
    (edge i).low ≠ (edge j).high ∧
    ((edge i).low = (edge j).low ∨ (edge i).high = (edge j).high →
      (edge i).n = (edge j).n)


/-- Total edge reward. -/
def Routes.reward {E} [Fintype E] (r : Q.Routes k E) (y L : Q.Flags) :=
  ∑ i, (r.edge i).reward y L

end OAI.NumberTheory.RankCircuits.SQ.Eng.Board
