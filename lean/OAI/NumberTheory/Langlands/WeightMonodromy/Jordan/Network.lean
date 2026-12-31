module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Schedule
public import OAI.NumberTheory.Langlands.StairStripe
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Reduction

/-!
# Frame bound ("band inequality") in an atlas

Part of the input at each arena of the extraction.

A common layout carries a stripe from reading `a` to reading `b`.
On several layouts refining the common layout, read lines in the
stripe. Suppose these together fit a frame (approximate basis). Then
the sum of the lines (which include `a`) is bounded by `b + (m-1)a`,
in the sense of pairing with any bounded point, where `m` is the
number of lines. There's also the column version with cohyperplanes.
We allow adding common fees supported by two lower readings.

The bound has to tolerate *varying* choice of lines fitting
the frame, across a layout fiber. Summation is standard finite
and precision cost of the frame is also standard.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

variable {P : Pad} {ι : Type} [Fintype ι] {J : Tags} {I : ι → Tags}

/-- Each side `i` has its own shape, with routes to a common shape.
All the coordinates and approximate basis can depend on the common tag `j`.
-/
def Concert
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (side : StairSide) (f : ∀ i, Route (I i) J)
    (a b : Read P.paper J) (line : ∀ i, Read P.paper (I i)) : Prop :=
  ∃ (k : ℕ) (s : ℕ → ℕ), (∀ n, k ≤ s n) ∧
    ∀ n (j : J n), ∃ (d : Stripe (P.paper.Ω n) (P.κ n → ι → Word K (s n))),
      d.base = a n j ∧ d.full = b n j ∧
        ∃ g, ApproxBasis g k ∧
          ∀ i t, f i n t = j → ∃ y, Fits k (g i) y ∧ d.along side y = line i n t

def bill {T : Tube} (side : StairSide) (m : ℕ) (a b fee : Pt T) : Pt T :=
  match side with
  | .line => b + ((m-1) • a + m • fee)
  | .col => a + ((m-1) • b + m • fee)

variable {T : Tube.{0}}

/-- Pairing law on frames in the atlas. -/
def Framed (X : Atlas T P.paper) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {J : Tags} {I : ι → Tags}
    {C : X.Shape J} {D : ∀ i, X.Shape (I i)} {f : ∀ i, Route (I i) J},
    (∀ i, X.Arrow (D i) C (f i)) →
    ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {side : StairSide} {a b : Read P.paper J} {line : ∀ i, Read P.paper (I i)},
      Concert K side f a b line →
      ∀ {p q : Read P.paper J}, p ≤ q → q ≤ a →
        ∀ (u v : ℕ) {z : Pt T}, Bd z →
          let r := u • (X.sheet C).ev (lit q) + v • (X.sheet C).ev (lit p)
          ∑ i, z ⬝ ((X.sheet (D i)).ev (lit (line i)) + r) ≤
            z ⬝ bill side (Fintype.card ι)
              ((X.sheet C).ev (lit a)) ((X.sheet C).ev (lit b)) r


end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-!
# Graph schemes for one-scale propagation

Extraction proof works with a sequence of boards (`Run`). Sides are
whole sequences of sides; batch of their shapes on one atlas.
The schemes follow the finite incidence `DD`.
* Early: high vertices and their orbits
* Late: late orbits
* Start: Early plus low vertices and edges
* Maps say the sheets are copied by a grading beam

A track has four tubes (arenas). Use it for a small network and,
in the return argument, also for a large network. Only small has
the horizontal endomap.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

abbrev Run := ℕ → Board

namespace Run
variable (b : Run)
abbrev High := ∀ n, (b n).High
abbrev Low := ∀ n, (b n).Low
abbrev Late (h : b.High) := ∀ n, (b n).Late (h n)
abbrev Early (h : b.High) := ∀ n, ¬ (b n).Late (h n)
abbrev H (h : b.High) : Tags := fun n => (b n).H (h n)
abbrev O (h : b.High) : Tags := fun n => (b n).O (h n)
abbrev L (l : b.Low) : Tags := fun n => (b n).L (l n)
abbrev orb (h : b.High) : Route (b.H h) (b.O h) := fun n => (b n).orb (h n)
abbrev Match (h h') (f : Route (b.O h) (b.O h')) :=
  ∀ n, (b n).Match (h n) (h' n) (f n)
abbrev Edges (l : b.Low) (h : b.High) : Tags := fun n => (b n).Edges (l n) (h n)
end Run

section
variable (T : Tube.{0}) (P : Pad) (b : Run)

structure Early extends Atlas T P.paper where
  framed : Framed toAtlas
  high (h) : Shape (b.H h)
  orbit (h) : Shape (b.O h)
  group (h) : Arrow (high h) (orbit h) (b.orb h)

structure Late extends Atlas T P.paper where
  framed : Framed toAtlas
  orbit (h) : b.Late h → Shape (b.O h)

structure Start extends Early T P b where
  low (l) : Shape (b.L l)
  edge (l h) : Shape (b.Edges l h)
  left (l h) : Arrow (edge l h) (low l) (fun _ w => w.val.1)
  right (l h) : Arrow (edge l h) (high h) (fun _ w => w.val.2)

end

section
variable {T V : Tube.{0}} {P : Pad} {b : Run}

namespace Early

variable (X : Early T P b)

abbrev hi (h) := X.sheet (X.high h)
abbrev mid (h) := X.sheet (X.orbit h)

def Matched : Prop :=
  ∀ (h h') (_ : b.Early h) (_ : b.Early h') (f), b.Match h h' f →
    X.Arrow (X.high h) (X.orbit h') (fun n w => f n (b.orb h n w))

structure Maps (g : Beam T V) (Y : Early V P b) : Prop where
  root : X.root.Copies g Y.root
  high (h) : (X.hi h).Copies g (Y.hi h)

def late : Late T P b where
  toAtlas := X.toAtlas
  framed := X.framed
  orbit h _ := X.orbit h

end Early

abbrev Late.endSheet (X : Late T P b) (h) (l) := X.sheet (X.orbit h l)
abbrev Start.lo (X : Start T P b) (l) := X.sheet (X.low l)

def Late.Matched (X : Late T P b) : Prop :=
  ∀ (h h') (l : b.Late h) (l' : b.Late h') (f), b.Match h h' f →
    X.Arrow (X.orbit h l) (X.orbit h' l') f

structure Late.Maps (X : Late T P b) (g : Beam T V) (Y : Late V P b) : Prop where
  root : X.root.Copies g Y.root
  orbit (h l) : (X.endSheet h l).Copies g (Y.endSheet h l)

end

structure Track where
  T0 : Tube.{0}
  T1 : Tube.{0}
  T2 : Tube.{0}
  T3 : Tube.{0}
  g1 : Beam T0 T1
  g2 : Beam T1 T2
  g3 : Beam T2 T3
  gh : Beam T3 T3

variable (G : Track) (P : Pad) (b : Run)

def Track.path : Beam G.T1 G.T3 := G.g3.comp G.g2

structure Launchpad where
  start : Start G.T0 P b
  anchor : Early G.T1 P b
  move : start.Maps G.g1 anchor

structure SmallNet extends Launchpad G P b where
  dest : Late G.T3 P b
  critical : anchor.Matched
  path : anchor.late.Maps G.path dest
  final : dest.Matched
  horiz : dest.Maps G.gh dest

structure LargeNet extends Launchpad G P b where
  middle : Early G.T2 P b
  dest : Late G.T3 P b
  second : anchor.Maps G.g2 middle
  critical : middle.Matched
  third : middle.late.Maps G.g3 dest
  final : dest.Matched

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-! Coupling two scales. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

abbrev Cord (a b : Run) := ∀ n, Link (a n) (b n)
variable {G : Track} {P Q : Pad} {a b : Run}

namespace Cord
variable (k : Cord a b)
abbrev Low (l l') (f : Route (b.L l) (a.L l')) :=
  ∀ n, (k n).MatchLow (l n) (l' n) (f n)
abbrev Late (h h') (f : Route (b.O h) (a.O h')) :=
  ∀ n, (k n).MatchLate (h n) (h' n) (f n)
end Cord

/-- Coupling the two networks on one track. Each relation says
that when restricting a large sheet to the smaller alphabet,
its readings agree with some small sheet. For low layouts, additionally
the restricted layout refines a given small low layout. For late
layouts, the same but with horizontal grading after grouping. -/
structure Coupled (k : Cord a b) (r : Reduction Q P)
    (X : SmallNet G P a) (Y : LargeNet G Q b) : Prop where
  root : r.Sync Y.anchor.root X.anchor.root
  low (l l') (f) : k.Low l l' f →
    ∃ S, r.Sync (Y.start.lo l) S ∧ S.Finer (X.start.lo l') f
  late (h h') (l) (l') (f) : k.Late h h' f →
    ∃ (D : X.dest.Shape (b.O h)) (S : Sheet G.T3 P.paper (a.O h')),
      r.Sync (Y.dest.endSheet h l) (X.dest.sheet D) ∧
      (X.dest.sheet D).Finer S f ∧
      S.Copies G.gh (X.dest.endSheet h' l')

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
