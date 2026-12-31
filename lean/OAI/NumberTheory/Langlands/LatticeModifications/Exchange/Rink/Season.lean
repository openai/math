module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Course

/-!
# Bin criterion and high-width scaling criterion for Exchange

A `Course` collects numerical data used across trials.
* `Spikes` lets us test each fixed X width (in a determining set)
  against arbitrarily high Y widths; it will yield `Growth`.
* `Lap` has the geometric tests and mass formulae on one cell.
* `Bin`: such trials with gate kernel control on refinements of
  one offset bin (with a collar).
* `Season`: quadrature via these bins as collars shrink.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair Filter
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S}
  (g : Game x y M ι)
  {W J : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  (D : Course W J)

def Spikes (Ω : M) (area : ℝ) : Prop :=
  ∀ p : ι → ℚ, 0 < p g.i → ∃ u : ι → ℚ, ∀ᶠ t : ℚ in atTop,
    ∃ w : W, ∃ᶠ n : ℝ in atTop,
      ∃ src tgt : x.ix, ∃ step : Step ι src tgt, ∃ b : Booth y,
        step.pos = (fun j => ((p + t • u) j : ℂ)) ∧ step.weight = 1 ∧
        Ticket g b (D.T / n ^ g.m) ∧ Pays g b step ∧
        g.d.mass b.box tgt Ω = area * D.ordinary n w ∧
        g.d.mass b.box src Ω = area * D.paid n w (p g.i)

structure Lap (c : Collar W) (Ω : M) (r : TicketRun x y ι)
    (area n value : ℝ) : Prop where
  works : Works g Ω r (n ^ g.m * value) (D.κ * area)
  tax : r.tax = D.T / n ^ g.m
  fee : r.fee = n + c.shift
  last : r.last = D.last
  whole : len S (y.wire r.b.box) = D.whole n
  core : rk (r.core r.b.shape.box) = D.core n
  base : g.d.mass r.b.box (r.plain 0) Ω = area * D.ordinary n D.x0
  bill_base : bill g Ω r.cut (r.plain 0) r.b.shape.box ≤ area * D.band c n D.x0
  paid (k : ℕ) : k < r.last → g.d.mass r.b.box (r.paid k) Ω =
    area * D.q k * D.paid n (D.high n k) (n + c.shift)
  bill_high (k : ℕ) : k < r.last →
    collision g Ω (r.step k).f r.b.box (r.cut r.b.shape.box) ≤
      area * D.q k * D.band c n (D.high n k)

variable (Ω : M) (area paired : M → ℝ)

structure Bin (c : Collar W) (value : ℝ) : Prop where
  exc : ExcLead (g.m + g.m) g.m D.κ c.R c.G
  refine_gate : ∃ w : ℝ → ℝ, Tendsto w atTop (nhds value) ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ᶠ n : ℝ in atTop,
      ∃ p : Finpartition Ω, ∃ r : M → ℝ,
        ∑ i ∈ p.parts, r i ≤ ε * n ^ (g.m + g.m) ∧
        ∀ i ∈ p.parts, ∃ t : TicketRun x y ι,
          Lap g D c i t (area i) n (w n) ∧ gateKernel g i t ≤ r i

structure SetUp : Prop where
  course : D.Valid g.m
  good : Good g
  area_add : Mask.Add area
  paired_add : Mask.Add paired
  area_nonneg (i) : 0 ≤ area i
  gallery (i) : i ≤ Ω → Gallery g i (paired i)
  growth (i) : i ≤ Ω → Growth g i

/-- `reading` is the offset integral of the m-th
coefficient, before multiplying by the factorial, contact factor,
or charge multiplier. -/
structure Season (reading : ℝ) : Prop extends SetUp g D Ω area paired where
  samples (ε : ℝ) (pos : 0 < ε) :
    ∃ p : Finpartition Ω, ∃ v : M → ℝ,
      |reading - ∑ i ∈ p.parts, area i * v i| ≤ ε ∧
      ∀ i ∈ p.parts, ∃ c : Collar W, Bin g D i area c (v i) ∧ D.error c ≤ ε

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
