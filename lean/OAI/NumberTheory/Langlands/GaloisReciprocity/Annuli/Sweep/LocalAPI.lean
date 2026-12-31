module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pressure

/-!
# Pressure upper bound: sweeping interface

Cf. Paper 8 F8. Ordinary single-color case.
The annulus estimates are not needed in this part except for providing control
at price changes (`rebate_ok`) and agreement at close points (`agree`), plus caps.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

open ArithmeticGeometry.Langlands

/-- Rational depth. -/
def RatDepth (x : ℝ) : Prop := ∃ q : ℚ, x = q

/-- Value group in depth coordinates is exactly ℚ. -/
structure RatValue (p : ℕ) (K : Type) [Norm K] : Prop where
  rat : ∀ (x : K) (d : ℝ), Depth p x d → RatDepth d
  full : ∀ d : ℝ, RatDepth d → ∃ x : K, Depth p x d

/-- Sweeping data augmenting the market. -/
structure Plan (p : ℕ) (K : Type) [NontriviallyNormedField K] (I : Type)
    extends Market K where
  z : I → K
  /-- Pairwise off-diagonal root contacts. -/
  pair : I → I → ℝ
  /-- Variance after grading. -/
  V : ℝ
  /-- Depth reached when entering level j, from higher prices. -/
  stage : ℕ → ℝ
  /-- Crossing allowance for discount to level j. -/
  rebate : ℕ → ℝ

variable {p : ℕ} {K : Type} [NontriviallyNormedField K]
  {I : Type} [Fintype I]

namespace Plan

variable (P : Plan p K I)

/-- Off-diagonal sum; self pair is zero. -/
def off (i : I) : ℝ := ∑ j, P.pair i j

/-- Initial load at depth t. -/
def load (i : I) (t : ℝ) : ℝ :=
  t + ∑ j, min (P.pair i j) t

def start : ℝ := P.stage P.top

def rebates : ℝ := ∑ j ∈ Finset.range P.top, P.rebate j

/-- Bounds with cap C and margin g, used with C≥1 and 0<g. -/
structure Sound [IsUltrametricDist K] (C g : ℝ) : Prop where
  open_dom : IsOpen P.dom
  in_dom : ∀ i (x : BLine K), x (P.z i) ≤ pRad p (P.stage 0) → x ∈ P.dom
  pair_depth : ∀ i j, i ≠ j → Depth p (P.z i - P.z j) (P.pair i j)
  pair_self : ∀ i, P.pair i i = 0
  pair_nonneg : ∀ i j, 0 ≤ P.pair i j
  pair_le : ∀ i j, P.pair i j ≤ P.start

  stage_nonneg : 0 ≤ P.stage 0
  stage_mono : ∀ j j', j ≤ j' → j' ≤ P.top → P.stage j ≤ P.stage j'
  stage_rat : ∀ j, j ≤ P.top → RatDepth (P.stage j)
  load_le : ∀ j, j ≤ P.top → ∀ i, P.load i (P.stage j) + g ≤ P.price j
  terminal : ∀ i, P.load i (P.stage 0) ≤ P.price 0 / 2
  price_rat : ∀ j, j ≤ P.top → RatDepth (P.price j)
  price_le : ∀ j, j ≤ P.top → P.price j ≤ C
  delta_ge : ∀ j, j < P.top → g ≤ P.delta j

  V_nonneg : 0 ≤ P.V
  capped : ∀ j, j ≤ P.top → ∀ x, BLine.pt x ∈ P.dom →
    P.normSq j x ≤ P.price j ^ 2 * C
  rebate_ok : ∀ j, j < P.top → ∀ i x, Deep p (x - P.z i) (P.stage j) →
    P.step j x / (2 * P.delta j) ≤ P.delta j * P.V / 2 + P.rebate j
  agree : ∀ j, j ≤ P.top → ∀ x y, BLine.pt x ∈ P.dom → BLine.pt y ∈ P.dom →
    Deep p (x-y) P.start → P.same j x y

end Plan

def terminalCoeff (C : ℝ) : ℝ := (3*C)^2 + C

/--
If the starting depth is sufficiently small (independent of the number of roots n),
pressure is controlled by rebates, the terminal term proportional to the minimum price,
and a small error. Only the market cap and margin need to be known.
-/
def Claim (p : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : Prop :=
  ∀ C g ε : ℝ, 1 ≤ C → 0 < g → 0 < ε →
    ∃ s : ℝ, 0 < s ∧ ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ (I : Type) [Fintype I] [Nonempty I] (P : Plan p K I), Fintype.card I = n →
    P.Sound C g → P.start ≤ s → ∀ T : ℝ, 0 < T → T ≤ C →
    P.Quote p h T P.z P.off P.V (P.rebates + P.price 0 * terminalCoeff C + ε)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
