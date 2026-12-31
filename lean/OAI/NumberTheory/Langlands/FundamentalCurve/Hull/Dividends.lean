module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Salary
public import OAI.Optimization.Langlands.CellProfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
public import OAI.NumberTheory.Langlands.ED.Width

/-!
# Dividends of a column interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Optimization.Langlands

open Reactor Entangle MeasureTheory ED
open scoped Matrix.Norms.Elementwise

variable {Ω : Type} [MeasurableSpace Ω]

/-- Income realized as a column interval in the post chart.
Here μ is a probability, `n` is multiplicity, `f` the salary. -/
structure Returns {M : Type} [CompleteLattice M] [Ranked M]
    (μ : Measure Ω) (n : Ω → ℕ) (f : Ω → Pay)
    (b : Chart M (Fin 2)) (K H : M) : Prop where
  le : K ≤ H
  regK : b.reg K
  regH : b.reg H
  mass : rk H - rk K = ∫ ω, (n ω : ℝ) ∂μ
  value (u) : b.d u H - b.d u K = ∫ ω, n ω * f ω u ∂μ
  call (u) (hu : u ∈ interior (tests (Fin 2))) (t) :
    cellProfit b.reg (b.d u) le t = ∫ ω, n ω * max (f ω u - t) 0 ∂μ

abbrev W₂ := Width (Fin 2)

/-- Only purely real plane widths will be used. -/
def RealEntries (W : W₂) : Prop := ∀ i j, (W.val i j).im = 0

def numbers (W : W₂) : Mat3 :=
  ![(W.val 0 0).re, (W.val 1 1).re, (W.val 0 1).re]

/-- Salary: mean plus score times the plane width matrix. -/
def dividend (g : Mat3) (h : ℝ) (W : W₂) : Pay :=
  read3 (g + h • numbers W)

/-- Pay seam from the downstream column theory.
`label` is the label random variable (joint across all rows).
At one fixed column:
* `cuts l` are cuts in the local model for label `l`;
* `sale l K H n W` asserts the segment [K,H] carries
  `n` copies of the model at width pulled back from `W`;
* `assemble` combines local cuts into a cut of the global chart.
Then `Dispenses` gives the income of every segment assembled from sales.
-/
def Dispenses {Λ : Type}
    (μ : Measure Ω) (label : Ω → Λ) (g : Ω → Mat3) (h : Ω → ℝ)
    {cuts : Λ → Type}
    (sale : ∀ l, cuts l → cuts l → ℕ → W₂ → Prop)
    {M : Type} [CompleteLattice M] [Ranked M]
    (assemble : (∀ l, cuts l) → M) (b : Chart M (Fin 2)) : Prop :=
  ∀ (K H : ∀ l, cuts l) (n : Λ → ℕ) (W : Λ → W₂),
    (∀ l, RealEntries (W l)) →
    (∀ l, sale l (K l) (H l) (n l) (W l)) →
    Returns μ (n ∘ label)
      (fun ω ↦ dividend (g ω) (h ω) (W (label ω)))
      b (assemble K) (assemble H)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
