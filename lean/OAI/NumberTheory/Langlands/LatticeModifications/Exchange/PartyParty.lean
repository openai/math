module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Mosaic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal

/-!
# Trial-supply certificate before batching

Criteria in terms of atoms. `Spike` supplies one test for
the high-width condition `Rink.Spikes`; `Round` supplies one
trial `Rink.Lap`.

Here `g` is the **atomic** game; the season is played at `g.batch`.
The Y panel shape fixes the Y-box index set. Use a width course with
all of these indices, weighted by 1 (includes any repetitions).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Pair Rink
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S}
  (g : Game x y M ι)
  {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim} (b : Budget)
  {W : Type} [AddCommGroup W] [Module ℝ W]

abbrev Game.batch : Game x.batch y.batch M ι :=
  ⟨g.d.batch, g.ψ, g.χ, g.i, g.axis, g.m, g.a, g.symbol⟩

namespace Party

abbrev Box (p : Panel dim) (b : Budget) := Panel.Index b (p := p) .box

abbrev face {b : Budget} (j : Box p b) := Panel.entry b .box j

variable {b} (D : Course W (Box p b))

def UnitWeights : Prop := ∀ j, j ∈ D.js ∧ D.p j = 1

structure Paid {i k : x.ix} (pos : ι → ℂ)
    (m : Mosaic y p) (f : Mor (x.wire i) (x.wire k)) : Prop where
  paid (Z) : (x.atom i).euler Z = MvPolynomial.eval pos (g.χ Z)
  earlier (Z) : (x.atom k).euler Z = MvPolynomial.eval (feeStep g pos) (g.χ Z)
  kernel (j : p.Point) (a) :
    (y.wire (m.tile j) ◁ₐ f).pull (g.d.ker (m.tile j) k a) = g.d.ker (m.tile j) i a

/-- Input for one test in `Rink.Spikes`. No trial laws needed. -/
structure Spike (Ω : M) (area n : ℝ) (pos : ι → ℂ) (w : W) (z : ℝ)
    {i k : x.ix} (m : Mosaic y p) (f : Mor (x.wire i) (x.wire k)) : Prop where
  ticket : ∃ P, Ticket g.batch (m.booth b P) (D.T / n ^ g.m)
  step : Paid g pos m f
  plain (j) : g.d.mass (m.tile (face j)) k Ω = area * D.B (w + n • D.v j)
  paid (j) : g.d.mass (m.tile (face j)) i Ω =
    area * (D.B (w + n • D.v j) - D.G (w + n • D.v j) z)

/-- Reading the cut at an atom with a spectator. -/
def Shows {u : y.ix} (C : Sb (y.wire u)) (s : S) {Z} (f : Mor Z (y.w s)) : Prop :=
  (y.atom u).Pos Z ∧ ((y.view u).map f).Monic ∧
    ((y.atom u).run s).inv.push ((y.view u).map f).range = y.real.sub ((tRight s).sub C)

/-- Y trial data: mosaic and inner / core cuts. -/
structure BoothCuts (y : Hall S) (p : Panel dim) where
  mosaic : Mosaic y p
  cut : ∀ j, Sb (y.wire (mosaic.tile j))
  core : ∀ j, Sb (y.wire (mosaic.tile j))

abbrev BoothCuts.pad (m : BoothCuts y p) (j : p.Point) (s : S) :=
  (tRight s).sub (m.cut j)

/-- X trial data: layered arrows and paid versions for layers k+1.
The layers past last are empty; one can assign arbitrary positions there. -/
structure Chain (x : Hall S) (ι : Type) where
  I : ℕ → Type
  [small (k) : Finite (I k)]
  base : I 0
  plain (k) : I k → x.ix
  edge (k) (a : I (k+1)) (i : I k) : Mor (x.wire (plain k i)) (x.wire (plain (k+1) a))
  pos (k : ℕ) : ι → ℂ
  paid (k) : I (k+1) → x.ix
  step (k) (i : I (k+1)) : Mor (x.wire (paid k i)) (x.wire (plain (k+1) i))

attribute [instance] Chain.small

variable (Ω : M)

def TestX (r : Chain x ι) (u : y.ix) (C : Sb (y.wire u)) : Prop :=
  Tight Ω (fun k i => g.d.ker u (r.plain k i))
    (fun k i => (tRight (x.wire (r.plain k i))).sub C)
    (fun k a i => y.wire u ◁ₐ r.edge k a i)

def TestY (m : BoothCuts y p) (i : x.ix) : Prop :=
  ∀ t : p.Test,
    Tight Ω (fun (k : ℕ) (s : t.Layer k) => g.d.ker (m.mosaic.tile (t.pt s)) i)
      (fun _ s => m.pad (t.pt s) (x.wire i))
      (fun k a s => m.mosaic.printArrow t k a s ▷ₐ x.wire i)

def charge (m : BoothCuts y p) (i : x.ix) (j : p.Point) : ℝ :=
  cost g Ω i (m.mosaic.tile j) (m.pad j (x.wire i))

def gateLoss {i : x.ix} (gate : Gate i) (u : y.ix) : ℝ :=
  rk ((y.wire u ◁ₐ gate.f).pull
    (amp gate.battery (g.d.ker u i Ω)))

/-- Inputs for a trial on one cell at one scale. -/
structure Round (c : Collar W) (area n value error : ℝ)
    (r : Chain x ι) (m : BoothCuts y p) (gate : Gate (r.plain 0 r.base)) : Prop where
  -- Y readings
  ticket : ∃ P, Ticket g.batch (m.mosaic.booth b P) (D.T / n ^ g.m)
  cut (s : S) : ∃ Z, ∃ f : Mor Z (y.w s), ∀ j, Shows (m.cut j) s f
  core (j) : m.core j ≤ m.cut j
  reads (s : S) : ∃ Z, ∃ f : Mor Z (y.w s),
    (∀ j, Shows (m.core j) s f) ∧
    g.ψ (y.cat.unpack Z) - g.ψ (y.cat.unpack (y.w s)) =
      len S s * (n ^ g.m * value)
  -- X chain
  low : Subsingleton (r.I 0)
  high (k) : k < D.last → D.q k = Nat.card (r.I (k+1))
  ends (k) : D.last < k → IsEmpty (r.I k)
  alternating : ∑ k ∈ Finset.range D.last, (-1)^k * D.q k = 1
  fee : 0 < n + c.shift
  pos (k) : k < D.last → r.pos k g.i = ((n + c.shift : ℝ) : ℂ)
  square (k) : bipro.matrix (r.edge k) ≫ₐ bipro.matrix (r.edge (k+1)) = 0
  step (k i) : Paid g (r.pos k) m.mosaic (r.step k i)
  -- Tests
  maps (j : p.Point) (k a i) (ω) :
    g.d.ker (m.mosaic.tile j) (r.plain k i) ω ≤
      (y.wire (m.mosaic.tile j) ◁ₐ r.edge k a i).pull
        (g.d.ker (m.mosaic.tile j) (r.plain (k+1) a) ω)
  x_bare (j) : TestX g Ω r (m.mosaic.tile j) ⊤
  x_cut (j) : TestX g Ω r (m.mosaic.tile j) (m.cut j)
  y_cut (k i) : TestY g Ω m (r.plain k i)
  -- Numerical
  whole (j) : len S (y.wire (m.mosaic.tile (face j))) = D.P (n • D.v j)
  exact_cost (j) : rk (m.core (face j)) = D.P (n • D.v j) - D.R (n • D.v j) n
  base (j) : g.d.mass (m.mosaic.tile (face j)) (r.plain 0 r.base) Ω =
    area * D.B (D.x0 + n • D.v j)
  bill_base (j) : charge g Ω m (r.plain 0 r.base) (face j) ≤
    area * (D.B (D.x0 + n • D.v j) - c.G (D.x0 + n • D.v j) n)
  paid (k i j) : g.d.mass (m.mosaic.tile (face j)) (r.paid k i) Ω =
    area * (D.B (D.high n k + n • D.v j) - D.G (D.high n k + n • D.v j) (n + c.shift))
  bill_high (k i j) : collision g Ω (r.step k i)
      (m.mosaic.tile (face j)) (m.cut (face j)) ≤
    area * (D.B (D.high n k + n • D.v j) - c.G (D.high n k + n • D.v j) n)
  -- Gate
  battery : len S gate.battery = 1
  input : len S gate.input = D.κ * area
  loss : (∑ᶠ j : Box p b, gateLoss g Ω gate (m.mosaic.tile (face j))) ≤ error

class PartyAPI : Prop where
  spike
    {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
    {x : Hall.{u} S} {y : Hall.{v} S} {g : Game x y M ι}
    {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim} {b : Budget}
    {W : Type} [AddCommGroup W] [Module ℝ W]
    {D : Course W (Box p b)} {Ω : M}
    {area n : ℝ} {pos : ι → ℂ} {w : W} {z : ℝ}
    {i k : x.ix} {m : Mosaic y p} {f : Mor (x.wire i) (x.wire k)}
    (h : Spike g D Ω area n pos w z m f) (unit : UnitWeights D) :
    ∃ i' k' : x.batch.ix, ∃ step : Step ι i' k', ∃ booth : Booth y.batch,
      step.pos = pos ∧ step.weight = 1 ∧
      Ticket g.batch booth (D.T / n ^ g.m) ∧ Pays g.batch booth step ∧
      g.batch.d.mass booth.box k' Ω = area * D.ordinary n w ∧
      g.batch.d.mass booth.box i' Ω = area * D.paid n w z
  round
    {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
    {x : Hall.{u} S} {y : Hall.{v} S} {g : Game x y M ι}
    {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim} {b : Budget}
    {W : Type} [AddCommGroup W] [Module ℝ W]
    {D : Course W (Box p b)} {Ω : M}
    {c : Collar W} {area n value error : ℝ} {r : Chain x ι}
    {m : BoothCuts y p} {gate : Gate (r.plain 0 r.base)} {bank : Bank S}
    (h : Round g D Ω c area n value error r m gate)
    (good : g.batch.d.Good bank) (cover : x.batch.Covers) (unit : UnitWeights D) :
    ∃ t : TicketRun x.batch y.batch ι,
      Lap g.batch D c Ω t area n value ∧ gateKernel g.batch Ω t ≤ error

end Party
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
