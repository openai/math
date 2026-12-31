module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.Welcomes
public import OAI.NumberTheory.Langlands.LatticeModifications.Cost
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Euler.Fee

/-!
# Numerical inputs for exchange of readings along a center

In a contest (`Game`), pair the center normal charge in X with a charge
`ψ` in Y. The hub `PlotAPI` applies to X paid for a center (x), vs Y
ordinary (y). This file describes the numerical chamber and geometric
test conditions for identifying those pair values with readings of Y records.
The exchange proof uses one Y price grid at a time.

* `Game`: the numerical setup (Y charge, X Euler polynomial, X normal symbol)
  plus a Y-active deal d against X atoms.
* `Gallery`: availability of pair interpolation, to be supplied via
  plotting on the paid-vs-ordinary overlap.
* `Growth`: chamber accessibility and exceptional-mass/tax bound
  for all orders (arbitrarily large and small).
* `Works`: raw geometric assertions for **one** scale, bin and mask-cell.
  A gate problem in one low-width X term; Koszul tests with Y requirement;
  image comparison on high X terms.
  Orders on the two sides need not match.
* `TrialAPI`: estimate with defects on a single mask. The asymptotic
  criterion is in `Rink`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Pair Euler Filter Finset MvPolynomial
open scoped Ac

universe u v
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S}

structure Game (x : Hall S) (y : Hall S) (M ι : Type) where
  d : Deal y x M
  ψ : y.cat → ℝ
  χ : x.cat → MvPolynomial ι ℂ
  i : ι
  axis : ι → ℂ
  m : ℕ
  a : ℝ
  symbol : MvPolynomial ι ℂ

variable (g : Game x y M ι)

structure Good : Prop where
  hall : y.Good
  complete : LengthComplete y.coeff
  proper : g.d.Proper
  lifts : g.d.Lifts
  charge : IsCharge g.ψ
  degree : ∃ n, ∀ Z, (g.χ Z).totalDegree ≤ n
  normal : NormalSymbol g.i g.axis g.m g.a g.symbol

/-- Interpolate the horizontal pairing value via the hub. -/
def Gallery (Ω : M) (paired : ℝ) : Prop :=
  ∃ (f : (x.cat → ℝ) →ₗ[ℝ] ℝ) (w : x.cat → ℝ),
    (∀ Z, eval 0 (diff g.symbol (g.χ Z)) = w Z) ∧
    f w = paired ∧
    ∀ {j} {u : g.d.OfferAt j}, g.d.Offered Ω u →
      f (x.atom j).euler = g.ψ (y.cat.unpack u.tgt)

/-- Numerical bound per unit box cost. -/
structure Ticket (b : Booth y) (tax : ℝ) : Prop where
  good : b.Good
  welcomes : b.screen.grid.Welcomes
  nonneg : 0 ≤ tax
  bound (Z) : |g.ψ Z| ≤ tax * b.price.mass Z

/-- X paid-to-earlier comparison pair. -/
structure Step (ι : Type) (src tgt : x.ix) where
  pos : ι → ℂ
  weight : ℝ
  f : Mor (x.wire src) (x.wire tgt)

def feeStep (p : ι → ℂ) : ι → ℂ :=
  p - p g.i • g.axis

structure Pays (b : Booth y) {src tgt : x.ix} (step : Step ι src tgt) : Prop where
  paid (Z) : (x.atom src).euler Z = (step.weight : ℂ) * eval step.pos (g.χ Z)
  earlier (Z) : (x.atom tgt).euler Z =
    (step.weight : ℂ) * eval (feeStep g step.pos) (g.χ Z)
  kernel (l : b.Label) (a) :
    (y.wire (b.idx l) ◁ₐ step.f).pull (g.d.ker (b.idx l) tgt a) = g.d.ker (b.idx l) src a

/-- Growth bound via testing `p + t u` on high rays of ordinary widths
(typically u = unit ordinary width). -/
def Growth (Ω : M) : Prop :=
  ∃ C : ℝ, ∀ p : ι → ℚ, 0 < p g.i → ∃ u : ι → ℚ, ∀ᶠ t : ℚ in atTop,
    ∃ src tgt : x.ix, ∃ step : Step ι src tgt, ∃ b : Booth y, ∃ tax : ℝ,
      step.pos = (fun j => ((p + t • u) j : ℂ)) ∧ step.weight = 1 ∧
      Ticket g b tax ∧ Pays g b step ∧
      tax * (g.d.mass b.box tgt Ω - g.d.mass b.box src Ω) ≤ C * (p g.i : ℝ) ^ g.m

/-- Y-record tests as literal subobjects on the booth. -/
abbrev Cut (b : Booth y) := ∀ l : b.Label, Sb (y.wire (b.idx l))

abbrev Cut.pad {b : Booth y} (h : Cut b) (l : b.Label) (s : S) :=
  (tRight s).sub (h l)

abbrev encloses {b : Booth y} (h : Cut b) (s : S) {Z}
    (f : Mor Z (y.w s)) : Prop :=
  b.screen.grid.Mono f ∧ ∀ l, ((y.atom (b.idx l)).run s).inv.push
    ((b.screen.view l).map f).range = y.real.sub (h.pad l s)

/-- Record reading, *minus* the reading of no requirement. -/
def CutEarns {b : Booth y} (h : Cut b) (value : ℝ) : Prop :=
  ∀ s : S, ∃ Z, ∃ f : Mor Z (y.w s),
    encloses h s f ∧
    g.ψ (y.cat.unpack Z) - g.ψ (y.cat.unpack (y.w s)) =
      len S s * value

structure Gate (j : x.ix) where
  input : S
  battery : S
  f : Mor input (battery ⊗ₒ x.wire j)

structure TicketRun (x : Hall S) (y : Hall S) (ι : Type) where
  b : Booth y
  tax : ℝ
  /-- May now be the very record we're interested in. -/
  cut : Cut b
  /-- The record of interest, imposing a possibly stronger requirement. -/
  core : Cut b
  fee : ℝ
  /-- Last nonzero position in the Koszul test. -/
  last : ℕ
  plain : ℕ → x.ix
  edge (k) : Mor (x.wire (plain k)) (x.wire (plain (k + 1)))
  gate : Gate (plain 0)
  paid : ℕ → x.ix
  step (k) : Step ι (paid k) (plain (k + 1))

variable (Ω : M) (r : TicketRun x y ι)

abbrev cost (j : x.ix) (l : y.ix) :=
  maskCost Ω (g.d.ker l j)

def bill {b : Booth y} (h : Cut b) (j : x.ix) (l : b.Label) : ℝ :=
  cost g Ω j (b.idx l) (h.pad l (x.wire j))

/-- For comparison, charge through the joined images twice, subtracting
the cut bill. In the case of containment within the cut this reduces
to the bill itself. -/
def collision {i k : x.ix} (f : Mor (x.wire i) (x.wire k))
    (j : y.ix) (U : Sb (y.wire j)) : ℝ :=
  2 * cost g Ω k j ((y.wire j ◁ₐ f).range ⊔ (tRight _).sub U) -
    cost g Ω k j ((tRight _).sub U)

def feeLeak (k : ℕ) : ℝ :=
  collision g Ω (r.step k).f r.b.box (r.cut r.b.shape.box) -
    g.d.mass r.b.box (r.paid k) Ω

/-- Loss on the raw one-cell output through the gate (Y booth box). -/
def gateKernel : ℝ :=
  rk ((y.wire r.b.box ◁ₐ r.gate.f).pull
    (amp r.gate.battery (g.d.ker r.b.box (r.plain 0) Ω)))

def gateLeak : ℝ :=
  (g.d.mass r.b.box (r.plain 0) Ω - len S (y.wire r.b.box ⊗ₒ r.gate.input)
    + 2 * gateKernel g Ω r)
  + (bill g Ω r.cut (r.plain 0) r.b.shape.box - rk (r.core.pad r.b.shape.box r.gate.input)
    + 2 * gateKernel g Ω r)

def loss : ℝ :=
  r.tax * (gateLeak g Ω r + ∑ k ∈ range r.last, feeLeak g Ω r k)

def xTest (l : r.b.Label) (v : Sb (y.wire (r.b.idx l))) : Prop :=
  Saturates
    (fun k => cost g Ω (r.plain k) (r.b.idx l) ((tRight _).sub v))
    (fun k => cost g Ω (r.plain (k + 1)) (r.b.idx l)
      ((y.wire (r.b.idx l) ◁ₐ r.edge k).push ((tRight _).sub v)))

def yTest {b : Booth y} (h : Cut b) (j : x.ix) : Prop :=
  ∀ t, Saturates (fun k => bill g Ω h j (b.shape.atTerm t k))
    (fun k => cost g Ω j _ <|
      (b.edge t k ▷ₐ x.wire j).push (h.pad _ _))

structure Works (value size : ℝ) : Prop extends Ticket g r.b r.tax where
  fee_pos : 0 < r.fee
  reads : CutEarns g r.core value
  cut (s : S) : ∃ Z, ∃ f : Mor Z (y.w s), encloses r.cut s f
  core (l) : r.core l ≤ r.cut l
  battery : len S r.gate.battery = 1
  input : len S r.gate.input = size
  ends (k) : r.last < k → aid (x.wire (r.plain k)) = 0
  complex (k) : r.edge k ≫ₐ r.edge (k + 1) = 0
  maps (l : r.b.Label) (k : ℕ) (a) :
    g.d.ker (r.b.idx l) (r.plain k) a ≤
      (y.wire (r.b.idx l) ◁ₐ r.edge k).pull (g.d.ker (r.b.idx l) (r.plain (k + 1)) a)
  x_bare (l) : xTest g Ω r l ⊤
  x_cut (l) : xTest g Ω r l (r.cut l)
  y_cut (k) : yTest g Ω r.cut (r.plain k)
  weight : ∑ k ∈ range r.last, (-1) ^ k * (r.step k).weight = 1
  step (k) : k < r.last → Pays g r.b (r.step k)
  step_fee (k) : k < r.last → (r.step k).pos g.i = r.fee

/-- Multiplier taking an order coefficient to a pairing value. -/
def factor : ℝ := g.a * g.m.factorial

class TrialAPI : Prop where
  bound
    {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
    {x : Hall.{u} S} {y : Hall.{v} S}
    {g : Game x y M ι} {Ω : M} {r : TicketRun x y ι} {paired value size : ℝ}
    (h : Good g) (hg : Gallery g Ω paired) (hs : Growth g Ω)
    (hw : Works g Ω r value size) :
    |r.fee ^ g.m * paired - factor g * (size * value)| ≤ |factor g| * loss g Ω r

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
